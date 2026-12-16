module

public import UniqueCFT.Conformal.Magnetic.HeatProbe
import Mathlib.MeasureTheory.Integral.Prod

/-! A single point against an arbitrary spatial probe. Integrating
only the shrinking variable first keeps the bound independent of its
height and permits signed tests on the other side. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open MeasureTheory Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory GNS.Spectrum ClosedSubmodule
open scoped Topology InnerProductSpace

variable {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {R : WightmanFamily 2} {t : ℝ}

private theorem trial_integral_bound {u : trials} {r : ℝ} (hu : UnitTrial u r)
    {f : Place → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) :
    |∫ x, u.val x * f x| ≤ C := by
  refine abs_integral_le_integral_abs.trans
    ((integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      ((trial_integrable u).mul_const C) (Eventually.of_forall fun x => ?_)).trans_eq ?_)
  · change |u.val x * f x| ≤ u.val x * C
    rw [abs_mul, abs_of_nonneg (hu.nonneg x)]
    exact mul_le_mul_of_nonneg_left (hf x) (hu.nonneg x)
  · rw [integral_mul_const, hu.mass, one_mul]

theorem heat_integral_limit (hμ : IsSubsequentialScalingLimit ν q a μ)
    (hK : RepresentsSeparatedMoments μ K) (ht : 0 < t) (u : trials) (y : Place) :
    Tendsto (fun n => ∫ z, spatialWeight u (moveTrial y (pointTrial n)) z * heatKernel K t z)
      atTop (𝓝 (∫ x, u.val x * heatKernel K t (x,y))) := by
  let f (n : ℕ) (x z : Place) :=
    spatialWeight u (moveTrial y (pointTrial n)) (x,z) * heatKernel K t (x,z)
  have hi (n) := integrable_heatKernel hμ hK ht u (moveTrial y (pointTrial n))
  have he (n) : (∫ z, spatialWeight u (moveTrial y (pointTrial n)) z * heatKernel K t z) =
      ∫ x, ∫ z, f n x z := integral_prod _ (hi n)
  have hs (n x) : (∫ z, f n x z) =
      u.val x * ∫ z, (pointTrial n).val z * heatKernel K t (x,z+y) := by
    rw [← integral_const_mul]
    conv_lhs => rw [← integral_add_right_eq_self _ y]
    simp only [f, spatialWeight, moveTrial_apply, add_sub_cancel_right, mul_assoc]
  simp_rw [he]
  refine tendsto_integral_of_dominated_convergence (fun x => |u.val x| * radial K (t/2))
    (fun n => (hi n).integral_prod_left.aestronglyMeasurable)
    ((trial_integrable u).abs.mul_const _) ?_ ?_
  · intro n
    refine Eventually.of_forall fun x => ?_
    rw [hs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (trial_integral_bound (pointTrial_unit n) fun _ => heatKernel_bound hμ hK ht _) (abs_nonneg _)
  · refine Eventually.of_forall fun x => ?_
    have hc : Continuous (fun z : Place => heatKernel K t (x,z+y)) :=
      (heatKernel_continuous hK ht).comp
        (continuous_const.prodMk (continuous_id.add continuous_const))
    have hu := UnitTrial.average_limit pointTrial_unit HeatField.scale_tendsto hc
      (fun _ => heatKernel_bound hμ hK ht _)
    rw [zero_add] at hu
    exact (hu.const_mul _).congr fun n => (hs n x).symm

variable (P : Profile) (hμ : IsSubsequentialScalingLimit ν q a μ)
    (hK : RepresentsSeparatedMoments μ K) (hR : IsWightmanReconstruction μ R)

theorem heatPoint_pairing (ht : 0 < t) (u : trials) (y : Place) :
    ⟪(timeHeat R).T t (magneticVector P hμ hK hR u),
      GNS.translation R (join 0 y) (heatPoint P hμ hK hR t)⟫_ℝ =
      ∫ x, u.val x * heatKernel K (t+t) (x,y) := by
  have he := heat_integral_limit hμ hK (add_pos ht ht) u y
  refine tendsto_nhds_unique (tendsto_const_nhds.inner (𝕜 := ℝ)
    (moved_limit P hμ hK hR ht y)) ?_
  exact he.congr fun _ => (magnetic_pair P hμ hK hR ht.le ht.le (add_pos ht ht) _ _).symm

end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
