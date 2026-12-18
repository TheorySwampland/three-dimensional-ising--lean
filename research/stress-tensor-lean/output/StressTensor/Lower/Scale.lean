module

public import StressTensor.Lower.Vector
public import StressTensor.Lower.Frame
import UniqueCFT.Field.Scale
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Scaling a fixed separated experiment. The scale of the two magnetic
evaluations in L² is exactly the scale in the Ward response apart from
the one spatial derivative. There is no estimate on the stress here. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower

open MeasureTheory QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {R Δ : ℝ} {μ : FieldLaw} {v : Fin 3 → RealTest} {f g : RealTest}

def rescale (hR : 0 < R) : RealTest →L[ℝ] RealTest :=
  dilateTest R⁻¹ (inv_pos.mpr hR)

theorem rescale_apply (hR : 0 < R) (f : RealTest) (y : Point 2) :
    rescale hR f y = f (R⁻¹ • y) := rfl

theorem rescale_compact (hR : 0 < R) (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    HasCompactSupport (rescale hR f : Point 2 → ℝ) := by
  let e : Point 2 ≃L[ℝ] Point 2 :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 R⁻¹ (inv_pos.mpr hR).ne')
  exact hf.comp_homeomorph e.toHomeomorph

theorem rescale_partial (hR : 0 < R) (f : RealTest) (i : Fin 3) :
    partialTest i (rescale hR f) = R⁻¹ • rescale hR (partialTest i f) := by
  ext x
  rw [Ward.partial_apply, smul_apply, rescale_apply, Ward.partial_apply,
    show ⇑(rescale hR f) = (fun y => f (R⁻¹ • y)) by rfl, fderiv_comp_smul, smul_apply]

theorem Probe.rescale {x : Point 2} (hf : Probe x 1 f) (hR : 0 < R) :
    Probe (R • x) R (Lower.rescale hR f) := by
  refine ⟨rescale_compact hR hf.compact, fun y => hf.nonneg _,
    by rw [rescale_apply, inv_smul_smul₀ hR.ne']; exact hf.center, ?_⟩
  have hs : tsupport ⇑(Lower.rescale hR f) ⊆ {y | ‖y - R • x‖ ≤ R / 10} := by
    refine closure_minimal (fun y hy => ?_)
      (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
    have he := hf.support (R⁻¹ • y) (subset_tsupport _ hy)
    change ‖y - R • x‖ ≤ R / 10
    have hn := mul_le_mul_of_nonneg_left he hR.le
    have heq := norm_smul R (R⁻¹ • y - x)
    rw [Real.norm_of_nonneg hR.le, smul_sub, smul_inv_smul₀ hR.ne'] at heq
    rw [← heq, mul_one_div] at hn
    exact hn
  exact fun _ hy => hs hy

theorem Pair.rescale (hp : Pair 1 f g) (hR : 0 < R) :
    Pair R (Lower.rescale hR f) (Lower.rescale hR g) := by
  have he : R • far 1 = far R := by
    funext i
    by_cases hi : i = 0 <;> simp [far, hi, mul_comm]
  exact ⟨hR, by simpa only [smul_zero] using hp.left.rescale hR,
    by simpa only [he] using hp.right.rescale hR⟩

theorem Velocity.rescale (hv : Velocity 1 v) (hR : 0 < R) :
    Velocity R (fun i => Lower.rescale hR (v i)) := by
  refine ⟨fun i => rescale_compact hR (hv.compact i), ?_, ?_, ?_⟩
  · unfold divergence
    simp only [rescale_partial, ← Finset.smul_sum, ← map_sum]
    rw [show (∑ i, partialTest i (v i)) = 0 from hv.solenoidal, map_zero, smul_zero]
  · intro x hx i
    rw [rescale_apply]
    apply hv.inner
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le, inv_mul_lt_iff₀ hR]
    linarith
  · intro x hx i
    rw [rescale_apply]
    apply hv.outer
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le, lt_inv_mul_iff₀ hR]
    linarith

theorem rescale_strain (hR : 0 < R) (v : Fin 3 → RealTest) (x : Point 2) :
    strain (fun i => rescale hR (v i)) x = R⁻¹ • strain v (R⁻¹ • x) := by
  ext i j
  simp only [strain, Matrix.of_apply, Matrix.smul_apply, rescale_partial,
    smul_apply, rescale_apply, smul_eq_mul]
  ring

def factor (Δ R : ℝ) : ℝ := ((R⁻¹) ^ (Δ - 3)) ^ 2

theorem factor_pos (Δ : ℝ) (hR : 0 < R) : 0 < factor Δ R :=
  pow_pos (Real.rpow_pos_of_pos (inv_pos.mpr hR) _) _

theorem response_rescale (hm : Magnetic μ Δ) (hR : 0 < R) (hp : Pair 1 f g)
    (hv : Velocity 1 v) :
    Ward.response μ 0 (fun i => rescale hR (v i)) ![rescale hR f, rescale hR g] =
      R⁻¹ * (factor Δ R * Ward.response μ 0 v ![f,g]) := by
  rw [(hp.rescale hR).response (hv.rescale hR), hp.response hv, rescale_partial]
  have hh := mixedMoment_dilation hm.scale (inv_pos.mpr hR) ![-partialTest 0 f, g]
  change mixedMoment μ (fun i => rescale hR (![-partialTest 0 f,g] i)) =
    factor Δ R * _ at hh
  rw [← hh]
  simp only [mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_neg, map_smul, smul_eq_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  ring

theorem vector_rescale (hm : Magnetic μ Δ) (hR : 0 < R) (f g : RealTest) :
    ‖hm.vector (rescale hR f) (rescale hR g)‖ = factor Δ R * ‖hm.vector f g‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (factor_pos Δ hR).le (norm_nonneg _))).mp
  rw [hm.vector_sq, mul_pow, hm.vector_sq]
  have he : Fin.append ![rescale hR f, rescale hR g] ![rescale hR f, rescale hR g] =
      (fun i => rescale hR (Fin.append ![f,g] ![f,g] i)) := by
    funext i
    fin_cases i <;> rfl
  rw [he, rescale, mixedMoment_dilation hm.scale]
  simp only [factor, ← pow_mul, show 2 * 2 = (2+2 : ℕ) from rfl]

def totalCost (v : Fin 3 → RealTest) : ℝ := ∫ x, cost (strain v x)

theorem totalCost_rescale (hR : 0 < R) (v : Fin 3 → RealTest) :
    totalCost (fun i => rescale hR (v i)) = R ^ 2 * totalCost v := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Point 2)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 3 => (volume : Measure ℝ))
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  simp only [totalCost, rescale_strain, cost_smul, abs_of_pos (inv_pos.mpr hR)]
  rw [integral_const_mul, Measure.integral_comp_inv_smul volume
    (fun x => cost (strain v x)) R, hd, abs_of_pos (pow_pos hR 3), smul_eq_mul]
  field_simp

end StressTensor.Lower
end
