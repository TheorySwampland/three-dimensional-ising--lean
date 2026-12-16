module

public import UniqueCFT.Conformal.Domain.TraceMajorant
public import UniqueCFT.Conformal.Domain.TraceWeight

/-! The covariance of two independently shrinking positive layers
has a common limit. The integrable majorant lives on the spatial
product and has the correct two-dimensional scaling. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open Filter MeasureTheory Set QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped InnerProductSpace Topology

variable (P : Profile) {Δ c B r : ℝ} {p : Place} {u : trials}

def Profile.term (P : Profile) (u : trials) (Δ c : ℝ) (i : ℕ × ℕ)
    (w : (Place × Place) × (ℝ × ℝ)) :=
  P.weight i w.2 * pairing Δ c u w.1 w.2

theorem Profile.measurable_term (i : ℕ × ℕ) : Measurable (P.term u Δ c i) := by
  have hc : Continuous (fun w : (Place × Place) × (ℝ × ℝ) =>
      radius (join w.2.2 w.1.2 - join w.2.1 w.1.1)) := by
    have h₁ : Continuous (fun w : (Place × Place) × (ℝ × ℝ) => join w.2.2 w.1.2) :=
      continuous_join.comp ((continuous_snd.comp continuous_snd).prodMk
      (continuous_snd.comp continuous_fst))
    have h₂ : Continuous (fun w : (Place × Place) × (ℝ × ℝ) => join w.2.1 w.1.1) :=
      continuous_join.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.comp continuous_fst))
    exact (show Continuous radius by unfold radius; fun_prop).comp (h₁.sub h₂)
  exact ((P.continuous_weight i).measurable.comp measurable_snd).mul
    (((u.property.1.continuous.measurable.comp (measurable_fst.comp measurable_fst)).mul
      (u.property.1.continuous.measurable.comp (measurable_snd.comp measurable_fst))).mul
      ((hc.measurable.pow_const _).mul measurable_const))

theorem Profile.integrable_term (h : Placed u p r B) (hlo : 0 ≤ Δ)
    (hi : Integrable (majorant Δ c p r B)) (i : ℕ × ℕ) :
    Integrable (P.term u Δ c i) ((volume : Measure (Place × Place)).prod volume) := by
  refine (hi.mul_prod (P.integrable_weight i)).mono'
    (P.measurable_term i).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae spatial_ae] with w hw
  rw [Profile.term, Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.nonneg_weight _ _), mul_comm]
  exact mul_le_mul_of_nonneg_right (placed_bound h hlo hw w.2) (P.nonneg_weight _ _)

theorem Profile.tendsto_term (h : Placed u p r B) (hlo : 0 ≤ Δ)
    (hi : Integrable (majorant Δ c p r B)) :
    Tendsto (fun i => ∫ w, P.term u Δ c i w) atTop
      (𝓝 (∫ z, pairing Δ c u z 0)) := by
  have he (i : ℕ × ℕ) : (∫ w, P.term u Δ c i w) =
      ∫ z, ∫ t, P.weight i t * pairing Δ c u z t :=
    integral_prod _ (P.integrable_term h hlo hi i)
  simp_rw [he]
  refine tendsto_integral_filter_of_dominated_convergence
    (majorant Δ c p r B) (Eventually.of_forall fun i =>
      (P.integrable_term h hlo hi i).integral_prod_left.aestronglyMeasurable) ?_ hi ?_
  · refine Eventually.of_forall fun i => ?_
    filter_upwards [spatial_ae] with z hz
    rw [Real.norm_eq_abs]
    exact P.bound_weight i (fun t _ => placed_bound h hlo hz t)
  · filter_upwards [spatial_ae] with z hz
    exact P.average (pairing_continuous Δ c u hz) (placed_bound h hlo hz)

variable {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {K : CorrelationKernel} (hμ : IsSubsequentialScalingLimit ν q a μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)

include hs hK

theorem Profile.pair_eq (i : ℕ × ℕ) (u : trials) :
    ⟪vector hμ (P.test u i.1),vector hμ (P.test u i.2)⟫_ℝ =
      ∫ w, P.term u Δ (radial K 1) i w := by
  rw [vector_inner hμ hs hK (P.test_compact u _) (P.test_compact u _),
    ← assemble_volume.integral_comp']
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  simp only [assemble_apply, P.test_join, Profile.term, Profile.weight, pairing]
  ring

theorem Profile.pair_limit (u : trials) :
    Tendsto (fun i : ℕ × ℕ =>
      ⟪vector hμ (P.test u i.1),vector hμ (P.test u i.2)⟫_ℝ) atTop
      (𝓝 (∫ z, pairing Δ (radial K 1) u z 0)) := by
  obtain ⟨lo,hi⟩ := TwoPoint.dimension_bounds hμ hs hK
  have hlo : 0 ≤ Δ := by linarith
  obtain ⟨p,B,h⟩ := exists_placed u
  obtain ⟨_,_,hb⟩ := majorant_estimate hlo (show Δ < 1 by linarith) (radial K 1)
  exact (P.tendsto_term h hlo (hb 0 p B h.pos).1).congr fun i =>
    (P.pair_eq hμ hs hK i u).symm

end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
