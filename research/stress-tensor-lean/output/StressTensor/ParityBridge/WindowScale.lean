module

public import StressTensor.ParityBridge.WindowBase
public import UniqueCFT.Conformal.Radial.Dilation
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Ring

/-! Dilation changes the smoothing radius, integration region and density,
with a separate magnetic scaling factor for each of the two readings. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Radial UniqueCFT.Diamond StressTensor.Separation
open StressTensor.Orbit (Seed bump bump_apply smooth smoothSum smooth_eq_integral)
open Real (exp exp_pos)

variable {d : Fin 4} {R : ℝ} {f : Point 2 → ℝ}

theorem bump_pushScale (r : Seed) (t : ℝ) (ht : 0 < t) {k : ℝ} (hk : 0 < k) (x : Point 2) :
    pushScale k (bump r t ht x) = bump r (k*t) (mul_pos hk ht) (k • x) := by
  ext y
  rw [pushScale_apply hk, bump_apply, bump_apply, mul_inv_rev, mul_smul,
    smul_sub k⁻¹ y (k • x), inv_smul_smul₀ hk.ne', mul_pow, inv_pow]
  ring

theorem bump_sample (r : Seed) (t : ℝ) (ht : 0 < t) (Δ s : ℝ) (x : Point 2) (ω : TemperedField) :
    sample Δ s ω (bump r t ht x) =
    exp (-s*Δ) * ω (bump r (exp (-s)*t) (mul_pos (exp_pos _) ht) (exp (-s) • x)) := by
  rw [sample_apply, scaleTest, bump_pushScale r t ht (exp_pos _), map_smul, smul_eq_mul]

theorem Window.smooth_scale (hw : Window d R f) (r : Seed) (t : ℝ) (ht : 0 < t)
    (Δ s : ℝ) (g a : Fin 4) (ω : TemperedField) :
    smooth r t ht g a R f (sample Δ s ω) =
    smooth r (exp (-s)*t) (mul_pos (exp_pos _) ht) g a (exp (-s)*R) (scaleWeight Δ s f) ω := by
  rw [smooth_eq_integral _ _ _ _ _ _ _ hw.support,
    smooth_eq_integral _ _ _ _ _ _ _ (hw.scale Δ s).support]
  let k := exp (-s)
  have hk : 0 < k := exp_pos _
  let F := fun x : Point 2 => f x * (sample Δ s ω (bump r t ht (act g x)) *
    sample Δ s ω (bump r t ht (act a x)))
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  have he := Measure.integral_comp_inv_smul_of_nonneg volume F hk.le
  rw [hd, smul_eq_mul] at he
  have hi : (∫ x, F x) = ∫ y : Point 2, (k ^ 3)⁻¹ * F (k⁻¹ • y) := by
    rw [integral_const_mul, he, inv_mul_cancel_left₀ (pow_ne_zero _ hk.ne')]
  refine hi.trans (integral_congr_ae (.of_forall fun y => ?_))
  simp only [F, k, bump_sample, act_smul, smul_inv_smul₀ hk.ne', scaleWeight]
  ring

theorem Window.smoothSum_scale (hw : Window d R f) (r : Seed) (t : ℝ) (ht : 0 < t)
    (Δ s : ℝ) :
    smoothSum r t ht d R f ∘ sample Δ s =
    smoothSum r (exp (-s)*t) (mul_pos (exp_pos _) ht) d (exp (-s)*R) (scaleWeight Δ s f) := by
  funext ω
  simp only [Function.comp_apply, smoothSum]
  exact Finset.sum_congr rfl fun g _ => hw.smooth_scale r t ht Δ s g (op g d) ω

end StressTensor.Cone
end
