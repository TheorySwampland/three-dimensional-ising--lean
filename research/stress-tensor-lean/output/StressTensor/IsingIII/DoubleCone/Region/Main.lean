module

public import StressTensor.IsingIII.DoubleCone.Region.Inverse
public import Mathlib.Analysis.Complex.Basic

/-! Convexity of the two real-time chart regions. The spatial
radius in the double cone is the Euclidean norm of the last two entries. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open QFTInfra.Foundation

private def spatial (x : Point 2) : ℂ := ⟨x 1, x 2⟩

private theorem mem_cone_spatial (x : Point 2) : x ∈ cone ↔ |x 0| + ‖spatial x‖ < 1 := by
  simp only [cone, Set.mem_ofPred_eq, spatial, Complex.norm_def, Complex.normSq_mk, sq]

private theorem weighted_lt {p q r s a b : ℝ} (hp : p < r) (hq : q < s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : a * p + b * q < a * r + b * s := by
  rcases lt_or_eq_of_le ha with h | h
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp h)
      (mul_le_mul_of_nonneg_left hq.le hb)
  · have h' : 0 < b := by linarith only [h, hab]
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hp.le ha)
      (mul_lt_mul_of_pos_left hq h')

theorem convex_cone : Convex ℝ cone := by
  intro x hx y hy a b ha hb hab
  rw [mem_cone_spatial] at hx hy ⊢
  have he : spatial (a • x + b • y) = a • spatial x + b • spatial y := by
    apply Complex.ext <;> simp [spatial]
  have hs := norm_add_le (a • spatial x) (b • spatial y)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ha, abs_of_nonneg hb] at hs
  rw [he, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  refine lt_of_le_of_lt (add_le_add (abs_add_le _ _) hs) ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  linarith only [weighted_lt hx hy ha hb hab, hab]

theorem convex_wedge : Convex ℝ wedge := by
  intro x hx y hy a b ha hb hab
  change |x 0| < x 1 at hx
  change |y 0| < y 1 at hy
  change |a * x 0 + b * y 0| < a * x 1 + b * y 1
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact weighted_lt hx hy ha hb hab

end StressTensor.IsingIII.DoubleCone
end
