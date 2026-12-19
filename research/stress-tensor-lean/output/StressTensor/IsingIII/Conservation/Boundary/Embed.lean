module

public import StressTensor.IsingIII.Conservation.Boundary.Velocity

/-! # From periodic tests to local response contact -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation.Lattice

private theorem fits_cube (T : Finset Loc) : ∃ K : ℕ, T ⊆ cube K := by
  let r := fun p : Loc => Finset.univ.sup (fun i => (p i).natAbs)
  refine ⟨T.sup r, ?_⟩
  intro p hp
  apply mem_cube.mpr
  intro i
  have hi : (p i).natAbs ≤ r p := Finset.le_sup (f := fun j => (p j).natAbs) (Finset.mem_univ i)
  have hk : r p ≤ T.sup r := Finset.le_sup hp
  omega

variable {β : ℝ} {m : ℕ} {J : Fin 3 → Reading}

private theorem response_read {K : ℕ} {S V : Finset Loc} {G : Reading} {v : Loc → ℝ}
    (hJ : ∀ i, Reads (cube m) (J i)) (hS : S ⊆ cube K) (hV : V ⊆ cube K) (hG : Reads S G) :
    Reads (cube (K + margin m + 1)) (response J G V v) := by
  intro σ τ he
  have hm : m + 1 ≤ margin m := by unfold margin; omega
  unfold response
  rw [hG σ τ (fun p hp => he p (cube_mono (by omega) (hS hp)))]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  congr 1
  apply reads_divergence hJ
  exact fun x hx => he _ (cube_mono (by omega) (add_cube (hV hp) hx))

/-- If the two finite supports fit in radius `K`, the response passes
the conditional test already at radius `K + margin m`. -/
theorem contact_response_at (hp : PeriodicTest β m J) (hJ : ∀ i, Reads (cube m) (J i))
    {K : ℕ} {S V : Finset Loc} {G : Reading} {v : Loc → ℝ} (hS : S ⊆ cube K)
    (hV : V ⊆ cube K) (hG : Reads S G) (hv : ∀ p, p ∉ V → v p = 0)
    (hf : Flat (margin m) S v) : Contact β (K + margin m) (response J G V v) := by
  let N := 64 * (m + 1) + 2 * (K + margin m + 2) + 1
  let : NeZero N := ⟨by unfold N; omega⟩
  have hN : 2 * (K + margin m + 2) < N := by unfold N; omega
  have hn : 64 * (m + 1) < N := by unfold N; omega
  apply (contact_iff_total hN (response_read hJ hS hV hG) 0).mpr
  intro H hH
  let A := fun X : Path N => H X * G (sample 0 X)
  have hA : Observes ((block (0 : Point N) (K + margin m))ᶜ ∪ wrap N '' (S : Set Loc)) A := by
    intro X Y he
    apply congrArg₂ (· * ·)
    · exact hH X Y fun p h => he p (Or.inl h)
    apply hG
    intro p h
    rw [sample, sample, zero_add]
    exact he _ (Or.inr ⟨p, h, rfl⟩)
  have hw := flatOn_embedVelocity (N := N) (by omega) hS hV hv hf
  have he : (fun X => H X * response J G V v (sample 0 X)) =
      periodicResponse J A (embedVelocity N V v) := by
    funext X
    unfold periodicResponse response A
    rw [sum_embedVelocity (K := K) (by omega) hV hv, mul_assoc]
    simp only [translate_sample, zero_add]
  rw [he]
  exact hp hn hA hw

/-- A periodic identity for sufficiently large tori gives the infinite
lattice contact test, with independent velocity values at separated probes. -/
theorem relative_of_periodic (hp : PeriodicTest β m J) (hJ : ∀ i, Reads (cube m) (J i))
    {S V : Finset Loc} {G : Reading} {v : Loc → ℝ}
    (hG : Reads S G) (hv : ∀ p, p ∉ V → v p = 0) (hf : Flat (margin m) S v) :
    ∃ L : ℕ, Contact β L (response J G V v) := by
  obtain ⟨K, e⟩ := fits_cube (S ∪ V)
  exact ⟨K + margin m, contact_response_at hp hJ (Finset.subset_union_left.trans e)
    (Finset.subset_union_right.trans e) hG hv hf⟩

end StressTensor.IsingIII.Conservation.Lattice
