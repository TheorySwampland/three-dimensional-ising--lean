module

public import UniqueCFT.Lattice.Mirror.Cover.Front

/-! The normalized difference of two spins exchanged by the coordinate
mirror is a bounded mirror-odd observable on the first shell. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open RandomCurrent RandomCurrent.Graph IsingI.BoxHit Filter

variable {N R : ℕ} {i : Fin 3} {x : ↥(box N)}

theorem single_spin_odd (hR : 2 ≤ R) (hx : x.val = Pi.single i 1)
    {H : (↥(box N) → Bool) → ℝ} (hh : ∀ σ, |H σ| ≤ 1) (hhr : OnShell R H) :
    |spinAvg (fun σ => weight (graph (box N)) Finset.univ σ *
      ((DSS.sgn (σ x) - DSS.sgn (σ ((foldedBox N i).flip x))) * H σ))| ≤
      2 * ((foldedBox N i).vacuum * disagree (foldedBox N i) (upperShell N i 1)
        (upperShell N i R)) := by
  let F := fun σ : ↥(box N) → Bool =>
    (DSS.sgn (σ x) - DSS.sgn (σ ((foldedBox N i).flip x))) / 2
  have hF : ∀ σ, |F σ| ≤ 1 := by
    intro σ
    unfold F
    cases σ x <;> cases σ ((foldedBox N i).flip x) <;> norm_num [DSS.sgn]
  have ho : ∀ σ, F (σ ∘ (foldedBox N i).flip) = -F σ := by
    intro σ
    simp only [F, Function.comp_apply, (foldedBox N i).invol]
    ring
  have hf : OnShell 1 F := by
    intro σ τ h
    have hr := (mem_upperShell.mp (Cover.axial_mem_upperShell hx)).1.symm
    have ht : 1 = latticeRadius ((foldedBox N i).flip x).val := by
      rw [foldedBox_flip_val, mirror_radius, hr]
    unfold F
    rw [h x hr, h _ ht]
  have h := odd_frontShell (by omega : (1 : ℕ) ≠ R) hF hh hf hhr ho
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2))
  rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul]
  rw [← spinAvg_const_mul]
  apply le_of_eq
  congr 2
  funext σ
  unfold F
  ring

/-- Single-site version before the outer conditional expectation step. -/
theorem exists_single_odd_shell (ν : CriticalState) {M : ℕ} {C : ℝ}
    (hC : 0 < C) (hb : PatchBound ν M C) :
    ∃ D : ℝ, 0 < D ∧ ∀ R : ℕ, 2 ≤ R → ∀ i : Fin 3,
      ∀ᶠ N : ℕ in atTop, ∀ x : ↥(box N), x.val = Pi.single i 1 →
        ∀ H : (↥(box N) → Bool) → ℝ, (∀ σ, |H σ| ≤ 1) → OnShell R H →
        |spinAvg (fun σ => weight (graph (box N)) Finset.univ σ *
          ((DSS.sgn (σ x) - DSS.sgn (σ ((foldedBox N i).flip x))) * H σ))| ≤
          (foldedBox N i).vacuum * (D * Real.sqrt (density ν R) / (R : ℝ)) := by
  obtain ⟨A, hA, ha⟩ := exists_disagree_shell ν hC hb
  have h₁ := density_pos ν (r := 1) one_pos
  refine ⟨2 * A / Real.sqrt (density ν 1), by positivity, ?_⟩
  intro R hR i
  filter_upwards [ha 1 R one_pos (by omega) i] with N hN
  intro x hx H hh hhr
  refine (single_spin_odd hR hx hh hhr).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN (foldedBox N i).vacuum_pos.le)
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  rw [Nat.cast_one, Real.sqrt_div (density_pos ν (by omega : 0 < R)).le]
  ring

end UniqueCFT.Mirror
end
