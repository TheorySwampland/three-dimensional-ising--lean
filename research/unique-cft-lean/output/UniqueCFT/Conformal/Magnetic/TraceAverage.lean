module

public import UniqueCFT.Conformal.Magnetic.TraceCovariance
public import UniqueCFT.Conformal.Magnetic.TraceBound
public import UniqueCFT.Conformal.Domain.TraceWeight

/-! Covariances of the two time layers converge with no relation
between their widths. The limit kernel is the measured axial profile. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open Filter MeasureTheory Set QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped InnerProductSpace Topology

variable {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {u : trials} {p : Place} {D r B : ℝ}

theorem continuous_radial_pairing (hK : RepresentsSeparatedMoments μ K)
    (u : trials) {z : Place × Place} (hz : z.1 ≠ z.2) :
    Continuous (radialPairing K u z) := by
  have hc : Continuous (fun t : ℝ × ℝ => radius (join t.2 z.2 - join t.1 z.1)) := by
    have hj : Continuous (fun t : ℝ × ℝ => join t.2 z.2 - join t.1 z.1) :=
      (continuous_join.comp (continuous_snd.prodMk continuous_const)).sub
        (continuous_join.comp (continuous_fst.prodMk continuous_const))
    exact (show Continuous radius by unfold radius; fun_prop).comp hj
  exact continuous_const.mul ((radial_smooth hK).continuousOn.comp_continuous hc
    (fun t => (separation hz t).1.trans_le (separation hz t).2))

namespace Profile

variable (P : Profile)

def radialTerm (K : CorrelationKernel) (u : trials) (i : ℕ × ℕ)
    (w : (Place × Place) × (ℝ × ℝ)) :=
  P.weight i w.2 * radialPairing K u w.1 w.2

theorem measurable_radialTerm (hK : RepresentsSeparatedMoments μ K) (i : ℕ × ℕ) :
    Measurable (P.radialTerm K u i) := by
  have hc : Continuous (fun w : (Place × Place) × (ℝ × ℝ) =>
      radius (join w.2.2 w.1.2 - join w.2.1 w.1.1)) := by
    have h₁ : Continuous (fun w : (Place × Place) × (ℝ × ℝ) => join w.2.2 w.1.2) :=
      continuous_join.comp ((continuous_snd.comp continuous_snd).prodMk
        (continuous_snd.comp continuous_fst))
    have h₂ : Continuous (fun w : (Place × Place) × (ℝ × ℝ) => join w.2.1 w.1.1) :=
      continuous_join.comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.comp continuous_fst))
    exact (show Continuous radius by unfold radius; fun_prop).comp (h₁.sub h₂)
  have hm : Measurable (fun w : (Place × Place) × (ℝ × ℝ) =>
      radial K (radius (join w.2.2 w.1.2 - join w.2.1 w.1.1))) := by
    have hp (x : Point 2) : 0 ≤ radius x := (norm_nonneg x).trans (norm_le_euclidean_radius x)
    simpa only [Function.comp_def, abs_of_nonneg (hp _)] using (measurable_radial_abs hK).comp hc.measurable
  exact ((P.continuous_weight i).measurable.comp measurable_snd).mul
    (((u.property.1.continuous.measurable.comp (measurable_fst.comp measurable_fst)).mul
      (u.property.1.continuous.measurable.comp (measurable_snd.comp measurable_fst))).mul hm)

theorem radial_term_limit (hK : RepresentsSeparatedMoments μ K) (h : Placed u p r B)
    (hd : RadialControl K D) (hD : 0 < D) (hc : 0 ≤ traceCost K r)
    (hi : Integrable (radialMajorant K D p r B)) :
    Tendsto (fun i => ∫ w, P.radialTerm K u i w) atTop (𝓝 (∫ z, radialPairing K u z 0)) := by
  have ht (i : ℕ × ℕ) : Integrable (P.radialTerm K u i)
      ((volume : Measure (Place × Place)).prod volume) := by
    refine (hi.mul_prod (P.integrable_weight i)).mono'
      (P.measurable_radialTerm hK i).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae spatial_ae] with w hw
    rw [radialTerm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.nonneg_weight _ _), mul_comm]
    exact mul_le_mul_of_nonneg_right (h.radial_bound hd hD hc hw w.2) (P.nonneg_weight _ _)
  have he (i : ℕ × ℕ) : (∫ w, P.radialTerm K u i w) =
      ∫ z, ∫ t, P.weight i t * radialPairing K u z t := integral_prod _ (ht i)
  simp_rw [he]
  refine tendsto_integral_filter_of_dominated_convergence (radialMajorant K D p r B)
    (Eventually.of_forall fun i => (ht i).integral_prod_left.aestronglyMeasurable) ?_ hi ?_
  · refine Eventually.of_forall fun i => ?_
    filter_upwards [spatial_ae] with z hz
    rw [Real.norm_eq_abs]
    exact P.bound_weight i (fun t _ => h.radial_bound hd hD hc hz t)
  · filter_upwards [spatial_ae] with z hz
    exact P.average (continuous_radial_pairing hK u hz) (h.radial_bound hd hD hc hz)

theorem pair_radial (hμ : IsSubsequentialScalingLimit ν q a μ)
    (hK : RepresentsSeparatedMoments μ K) (i : ℕ × ℕ) (u : trials) :
    ⟪vector hμ (P.test u i.1), vector hμ (P.test u i.2)⟫_ℝ =
      ∫ w, P.radialTerm K u i w := by
  rw [vector_inner_radial hμ hK (P.test_compact u _) (P.test_compact u _),
    ← assemble_volume.integral_comp']
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  simp only [assemble_apply, P.test_join, radialTerm, weight, radialPairing]
  ring

theorem pair_limit_radial (hμ : IsSubsequentialScalingLimit ν q a μ)
    (hK : RepresentsSeparatedMoments μ K) (u : trials) :
    Tendsto (fun i : ℕ × ℕ => ⟪vector hμ (P.test u i.1), vector hμ (P.test u i.2)⟫_ℝ)
      atTop (𝓝 (∫ z, radialPairing K u z 0)) := by
  obtain ⟨D,hD,hd⟩ := exists_radial_control hμ hK
  obtain ⟨r,B,h⟩ := exists_placed u
  obtain ⟨_,_,he⟩ := radial_majorant_estimate hμ hK D
  have hc : 0 ≤ traceCost K r :=
    mul_nonneg (Real.rpow_nonneg h.pos.le _) (radial_nonneg hμ hK h.pos)
  exact (P.radial_term_limit hK h hd hD hc (he 0 r B h.pos).1).congr fun i =>
    (P.pair_radial hμ hK i u).symm

end Profile
end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
