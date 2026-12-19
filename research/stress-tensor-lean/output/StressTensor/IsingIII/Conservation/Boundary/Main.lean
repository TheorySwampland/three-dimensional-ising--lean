module

public import StressTensor.IsingIII.Conservation.Boundary.Weight

/-! # Contact from all periodic exterior probes -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation.Lattice

variable {N m : ℕ}

/-- The conditional weight only needs the block of starting sites
and their positive neighbours. -/
theorem blockWeight_reads (β : ℝ) (m : ℕ) : Reads (cube (m+2)) (blockWeight β m) := by
  intro σ τ he
  have hv {x : Loc} (hx : x ∈ cube (m+2)) : value σ x = value τ x := by
    rw [value, value, he _ hx]
  unfold blockWeight
  congr 2
  apply Finset.sum_congr rfl
  intro p hp
  rw [hv (cube_mono (by omega) hp)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => hv (add_cube (m := m+1) (n := 1) hp (axis_mem i))

variable [NeZero N] {β : ℝ} {F : Reading}

open scoped Classical in
private theorem exterior_sums (a : Point N) (m : ℕ) (f : Path N → ℝ) :
    (∀ G : Path N → ℝ, Observes (block a m)ᶜ G → ∑ X, G X * f X = 0) ↔
      ∀ X, (∑ Y : Path N with outside a m Y = outside a m X, f Y) = 0 := by
  classical
  constructor
  · intro ht X
    let G := fun Y => if outside a m Y = outside a m X then (1 : ℝ) else 0
    have hg : Observes (block a m)ᶜ G := by
      intro Y Z h
      unfold G
      rw [outside_eq.mpr h]
    simpa only [Finset.sum_filter, G, ite_mul, one_mul, zero_mul] using ht G hg
  intro ht G hg
  rw [← Finset.sum_fiberwise Finset.univ (outside a m) (fun Y => G Y * f Y)]
  apply Finset.sum_eq_zero
  intro b _
  by_cases hb : ∃ X, outside a m X = b
  · obtain ⟨X, rfl⟩ := hb
    rw [← mul_zero (G X), ← ht X, Finset.mul_sum]
    exact Finset.sum_congr rfl fun Y hy =>
      congrArg (fun c => c * f Y) (hg Y X (outside_eq.mp (Finset.mem_filter.mp hy).2))
  apply Finset.sum_eq_zero
  exact fun Y hy => False.elim (hb ⟨Y, (Finset.mem_filter.mp hy).2⟩)

open scoped Classical in
private theorem weighted_fiber (hN : 2 * (m + 2) < N) (hr : Reads (cube (m+1)) F)
    (a : Point N) (X : Path N) (σ : State) (he : ∀ p ∈ cube (m+2), sample a X p = σ p)
    (β : ℝ) :
    (∑ Y : Path N with outside a m Y = outside a m X, F (sample a Y) * pathWeight β Y) *
        blockWeight β m (sample a X) =
      (∑ η : ↥(cube m) → Bool, F (fill m σ η) * blockWeight β m (fill m σ η)) *
        pathWeight β X := by
  rw [sum_on_exterior (m := m) (by omega), Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro η _
  have hs : ∀ p ∈ cube (m+2), sample a (implant a m X η) p = fill m σ η p := by
    intro p hp
    rw [sample_implant hN _ _ _ hp, fill, fill, he _ hp]
  have hf := hr _ _ (fun p hp => hs p (cube_mono (by omega) hp))
  have hw := blockWeight_reads β m _ _ hs
  have hn : pathWeight β X ≠ 0 := Real.exp_ne_zero _
  have hb : blockWeight β m (sample a X) ≠ 0 := Real.exp_ne_zero _
  have heq := (div_eq_div_iff hn hb).mp (pathWeight_ratio hN β (outside_implant a m X η))
  rw [hf, mul_assoc, heq, hw, mul_assoc]

/-- The full exterior contact test is equivalent to annihilating every
periodic exterior observable. The two-site margin allows an arbitrary
exterior pattern on all sites used by the conditional weight. -/
theorem contact_iff_total (hN : 2 * (m + 2) < N) (hr : Reads (cube (m+1)) F)
    (a : Point N) :
    Contact β m F ↔ ∀ G : Path N → ℝ, Observes (block a m)ᶜ G →
      total β (fun X => G X * F (sample a X)) = 0 := by
  classical
  simp only [total, mul_assoc]
  rw [exterior_sums a m (fun X => F (sample a X) * pathWeight β X)]
  constructor
  · intro hc X
    have he := weighted_fiber hN hr a X (sample a X) (fun _ _ => rfl) β
    rw [hc _, zero_mul] at he
    exact (mul_eq_zero.mp he).resolve_right (Real.exp_ne_zero _)
  intro ht σ
  obtain ⟨X, hX⟩ := sample_realize hN a σ
  have he := weighted_fiber hN hr a X σ hX β
  rw [ht X, zero_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_right (Real.exp_ne_zero _)

end StressTensor.IsingIII.Conservation.Lattice
