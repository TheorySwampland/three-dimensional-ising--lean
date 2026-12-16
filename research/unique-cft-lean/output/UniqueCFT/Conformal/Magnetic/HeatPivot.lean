module

public import UniqueCFT.Conformal.Magnetic.HeatKernel
public import UniqueCFT.Analysis.Signed.Convergence
import UniqueCFT.Field.MomentDeterminationPositive

/-! A single positive reference pairing for all small spatial windows.
The reference is taken at time one and has radius one. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open Filter MeasureTheory Metric QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory GNS.Spectrum.Wick Coupling
open scoped Topology

variable {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel}

theorem Profile.limit_zero (P : Profile) (hμ : IsSubsequentialScalingLimit ν q a μ)
    (hK : RepresentsSeparatedMoments μ K) (u : trials) :
    (∫ ω, P.limit hμ u ω ∂μ.toMeasure) = 0 := by
  rw [Signed.integral_vector]
  have he := (P.converges_radial hμ hK u).inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := Lp.const 2 μ.toMeasure (1 : ℝ)))
  refine tendsto_nhds_unique he (tendsto_const_nhds.congr fun n => ?_)
  rw [← Signed.integral_vector, integral_congr_ae (vector_ae hμ _)]
  simpa only [mixedMoment, Fin.prod_const, pow_one] using
    (mixedMoment_eq_zero_of_odd hμ odd_one (fun _ : Fin 1 => P.test u n)).symm

private theorem radius_bound {z : Point 2} (hz : ‖z‖ ≤ 2) : radius z ≤ 4 := by
  unfold radius
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num,?_⟩
  calc
    _ ≤ ∑ _i : Fin 3, (2 : ℝ)^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← sq_abs, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm z i).trans hz) _
    _ ≤ _ := by norm_num

private theorem spatial_radius {x y : Place} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    radius (join 0 y + timeShiftVec 2 1 - join 0 x) ≤ 4 := by
  apply radius_bound
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mpr
  intro i
  cases i using Fin.cases
  · norm_num [timeVec_zero]
  · rename_i i
    simp only [Pi.sub_apply, Pi.add_apply, join_succ, timeShiftVec, Fin.succ_ne_zero,
      ite_false, add_zero]
    exact (norm_sub_le _ _).trans ((add_le_add ((norm_le_pi_norm y i).trans hy)
      ((norm_le_pi_norm x i).trans hx)).trans_eq (by norm_num))

private theorem pivot_bound (hμ : IsSubsequentialScalingLimit ν q a μ)
    (hK : RepresentsSeparatedMoments μ K) {u v : trials} {r : ℝ}
    (hu : UnitTrial u r) (hv : UnitTrial v 1) (hr : r ≤ 1) :
    radial K 4 ≤ ∫ z, spatialWeight u v z * heatKernel K 1 z := by
  have he : (∫ z, spatialWeight u v z) = 1 := by
    rw [Measure.volume_eq_prod]
    unfold spatialWeight
    rw [integral_prod_mul, hu.mass, hv.mass, one_mul]
  conv_lhs => rw [← one_mul (radial K 4), ← he, ← integral_mul_const]
  apply integral_mono ((spatialWeight_integrable u v).mul_const _)
    (integrable_heatKernel hμ hK zero_lt_one u v)
  intro z
  by_cases h : spatialWeight u v z = 0
  · simp [h]
  have h' := mul_ne_zero_iff.mp h
  have hx := (mem_closedBall.mp (hu.support h'.1)).trans hr
  have hy := mem_closedBall.mp (hv.support h'.2)
  rw [dist_zero_right] at hx hy
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hu.nonneg _) (hv.nonneg _))
  unfold heatKernel separatedKernel
  simp only [timeVec_zero, Prod.fst_zero, Prod.snd_zero]
  exact TwoPoint.radial_antitone hμ hK
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) (le_max_left _ _))
    (by norm_num : (0 : ℝ) < 4) (max_le (by norm_num) (spatial_radius hx hy))

theorem Profile.standard_overlap (P : Profile) (hμ : IsSubsequentialScalingLimit ν q a μ)
    (hK : RepresentsSeparatedMoments μ K) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    radial K 4 ≤ ∫ ω, P.limit hμ (standardTrial r hr) ω *
      shiftLp hμ (timeShiftVec 2 1) (P.limit hμ (standardTrial 1 zero_lt_one)) ω ∂μ.toMeasure := by
  have hp : 0 < timeShiftVec 2 1 0 := by rw [timeVec_zero]; norm_num
  rw [Signed.integral_product, P.limit_shifted hμ hK hp]
  exact pivot_bound hμ hK (standardTrial_unit r hr) (standardTrial_unit _ _) hr'

end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
