module

public import UniqueCFT.Analysis.Rigidity.Profile.Grid
public import UniqueCFT.Analysis.Quadrature.Pack
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A moving cutoff reduces a full grid sum to a finite box. The
loss in the mesh-normalized error depends on the physical volume. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

variable {b n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {R M : ℝ}
    {g : Vector → ℝ} {f h : Grid (Fin 3) → V}

theorem site_offset (b n : ℕ) (z : Grid (Fin 3)) :
    site b n z = Quadrature.offset (b^n) z := by
  funext i
  simp [site,Quadrature.offset,div_eq_inv_mul]

theorem grid_active (hb : 2 ≤ b) (hs : ∀ x, g x ≠ 0 → ‖x‖ ≤ R)
    (n : ℕ) {z : Grid (Fin 3)} (hz : z ∉ Quadrature.active (b^n) R) :
    g (site b n z) = 0 := by
  rw [site_offset,←add_zero (Quadrature.offset _ z)]
  exact Quadrature.outside_active (pow_pos (by omega : 0 < b) n)
    (fun x hx => not_ne_iff.mp fun hg => hx.not_ge (hs x hg)) (by simp) hz

theorem grid_sum (hb : 2 ≤ b) (hs : ∀ x, g x ≠ 0 → ‖x‖ ≤ R)
    (n : ℕ) (f : Grid (Fin 3) → V) :
    (∑' z, g (site b n z) • f z) =
      ∑ z ∈ Quadrature.active (b^n) R, g (site b n z) • f z := by
  refine tsum_eq_sum fun z hz => ?_
  rw [grid_active hb hs n hz,zero_smul]

theorem grid_error (hb : 2 ≤ b) (hR : 1 ≤ R) (hs : ∀ x, g x ≠ 0 → ‖x‖ ≤ R)
    (hM : 0 ≤ M) (hf : ∀ z, g (site b n z) ≠ 0 →
      ‖g (site b n z) • (f z - h z)‖ ≤ M) :
    ‖(((b:ℝ)^n)^3)⁻¹ • (∑' z, g (site b n z) • f z) -
      (((b:ℝ)^n)^3)⁻¹ • (∑' z, g (site b n z) • h z)‖ ≤ 729 * R^3 * M := by
  have hp := pow_pos (base_pos hb) n
  rw [grid_sum hb hs n f,grid_sum hb hs n h,←smul_sub,←Finset.sum_sub_distrib,
    norm_smul,Real.norm_of_nonneg (by positivity)]
  have hk := Quadrature.active_card (pow_pos (by omega : 0 < b) n) hR
  rw [Nat.cast_pow] at hk
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum (g := fun _ => M) fun z _ => ?_)) (by positivity :
      0 ≤ (((b:ℝ)^n)^3)⁻¹)).trans ?_
  · rw [←smul_sub]
    by_cases hz : g (site b n z) = 0
    · rwa [hz,zero_smul,norm_zero]
    exact hf z hz
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk hM)
    (by positivity : 0 ≤ (((b:ℝ)^n)^3)⁻¹)).trans_eq ?_
  field_simp
  ring

end UniqueCFT.Rigidity.Profile
end
