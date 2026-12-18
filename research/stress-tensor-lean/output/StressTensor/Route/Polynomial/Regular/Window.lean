module

public import StressTensor.Route.Polynomial.Regular.Seed
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Pi

/-! Change variables from a fixed physical window to a random displacement
of its center. This is an identity on every spin configuration. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open MeasureTheory QFTInfra.Foundation UniqueCFT UniqueCFT.Sampling
open QFTModel.Ising3D StressTensor.Separation

variable {R a : ℝ}

theorem integral_bump_displacement (r : Seed) (t : ℝ) (ht : 0 < t)
    (x : Point 2) (hx : ‖x‖ ≤ R) (u : Point 2 → ℝ) :
    (∫ y, bump r t ht x y * u y ∂localVolume (R+t)) =
      ∫ e, r.test e * u (x + t • e) ∂localVolume 1 := by
  let v (e : Point 2) := r.test e * u (x + t • e)
  have hv : (∫ e, v e ∂localVolume 1) = ∫ e, v e := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro e he
    refine mul_eq_zero_of_left ?_ _
    by_contra h
    exact he (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact r.support e h))
  have hb : (∫ y, bump r t ht x y * u y ∂localVolume (R+t)) =
      ∫ y, bump r t ht x y * u y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    refine mul_eq_zero_of_left ?_ _
    by_contra h
    apply hy
    rw [Metric.mem_closedBall, dist_zero_right, add_comm R]
    exact (show ‖y‖ ≤ ‖y-x‖ + ‖x‖ by
      simpa only [sub_add_cancel] using norm_add_le (y-x) x).trans
        (add_le_add (bump_support _ _ _ _ _ h) hx)
  have he (y : Point 2) : bump r t ht x y * u y = t⁻¹ ^ 3 * v (t⁻¹ • (y-x)) := by
    unfold v
    rw [bump_apply, smul_inv_smul₀ ht.ne', add_sub_cancel, mul_assoc]
  have hn : Module.finrank ℝ (Point 2) = 3 := by
    change Module.finrank ℝ (Fin 3 → ℝ) = 3
    rw [Module.finrank_pi, Fintype.card_fin]
  refine hb.trans (Eq.trans ?_ hv.symm)
  simp_rw [he]
  rw [integral_const_mul, integral_sub_right_eq_self (fun y => v (t⁻¹ • y)) x,
    Measure.integral_comp_inv_smul_of_nonneg volume _ ht.le, hn, smul_eq_mul,
    ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ht.ne'), one_mul]

variable (ν : CriticalState) (p : NormalizationTest) (P : Grid a)
    (r : Seed) (t : ℝ) (ht : 0 < t) (g h : Fin 4)

theorem readout_displacement (x : Point 2) (hx : ‖x‖ ≤ R) (σ : SpinConfiguration) :
    readout ν p P (R+t) (bump r t ht x) σ =
      ∫ e, r.test e * (spinValue σ (P.site (x + t • e)) / normalization ν p a)
        ∂localVolume 1 := by
  rw [readout, integral_bump_displacement r t ht x hx (fun y => spinValue σ (P.site y)),
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun e => ?_)
  dsimp only
  rw [div_eq_mul_inv, mul_comm (normalization ν p a)⁻¹, mul_assoc]

theorem paired_displacement (x : Point 2) (hx : ‖x‖ ≤ R) (σ : SpinConfiguration) :
    readout ν p (reflectedGrid P g) (R+t) (bump r t ht (act g x)) σ *
      readout ν p (reflectedGrid P h) (R+t) (bump r t ht (act h x)) σ =
      ∫ e, seedWeight r e * spinProduct ν p a (pairSites P g h (t • e) x) σ
        ∂configurationVolume 1 2 := by
  have hu (i : Fin 4) := readout_displacement ν p (reflectedGrid P i) r t ht
    (act i x) ((act_norm i x).trans_le hx) σ
  rw [hu g, hu h, ← integral_prod_mul,
    ← (measurePreserving_finTwoArrow (localVolume 1)).integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun e => ?_)
  dsimp only
  rw [seedWeight, spinProduct, Fin.prod_univ_two, Fin.prod_univ_two, ← mul_mul_mul_comm]
  rfl

end StressTensor.Orbit
end
