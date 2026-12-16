module

public import UniqueCFT.Conformal.Radial.Event

/-! The sphere projection is smoothing at positive radial distance.
Its superlevel sets have representatives in both local records, so
the projection preserves the integral on each such set. This argument
needs no identification with a conditional expectation on the sphere. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Coupling MeasureTheory Filter Set Submodule QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {μ : FieldLaw} {U : Set (Point 2)} {C : ℝ}

private theorem smooth_upper (hC : 0 < C)
    (h : ∀ A B : Set TemperedField, MeasurableSet[localField U] A →
      MeasurableSet[localField (outside 1)] B →
      μ.toMeasure.real (A ∩ B) ≤ C * μ.toMeasure.real A * μ.toMeasure.real B)
    {x : Ambient μ} (hx : x ∈ localSpace μ U) :
    ∀ᵐ ω ∂μ.toMeasure, ((sphere μ).starProjection x) ω ≤ C * ‖x‖ := by
  let ρ := μ.toMeasure
  let y := (sphere μ).starProjection x
  have hy : y ∈ sphere μ := (sphere μ).starProjection_apply_mem x
  have hi : AEStronglyMeasurable[localField (inside 1)] y ρ :=
    mem_lpMeas_iff_aestronglyMeasurable.mp hy.1
  have ho : AEStronglyMeasurable[localField (outside 1)] y ρ :=
    mem_lpMeas_iff_aestronglyMeasurable.mp hy.2
  let F := ho.mk y
  let B := {ω | C * ‖x‖ < F ω}
  have hb : MeasurableSet[localField (outside 1)] B :=
    measurableSet_lt measurable_const ho.stronglyMeasurable_mk.measurable
  have hb' := localField_le (outside 1) B hb
  let w := indicatorConstLp 2 hb' (measure_ne_top ρ B) (1 : ℝ)
  have hw : w ∈ sphere μ := by
    refine ⟨mem_lpMeas_iff_aestronglyMeasurable.mpr ?_,
      mem_lpMeas_indicatorConstLp (localField_le _) hb _⟩
    let A := {ω | C * ‖x‖ < hi.mk y ω}
    have ha : MeasurableSet[localField (inside 1)] A :=
      measurableSet_lt measurable_const hi.stronglyMeasurable_mk.measurable
    have hm : StronglyMeasurable[localField (inside 1)] (A.indicator (fun _ => (1:ℝ))) :=
      stronglyMeasurable_const.indicator ha
    refine hm.aestronglyMeasurable.congr (EventuallyEq.trans ?_ indicatorConstLp_coeFn.symm)
    filter_upwards [hi.ae_eq_mk,ho.ae_eq_mk] with ω hi' ho'
    simp only [indicator,A,B,F,mem_ofPred_eq,←hi',←ho']
  have hpres : (∫ ω in B, F ω ∂ρ) = ∫ ω in B, x ω ∂ρ := by
    rw [integral_congr_ae (ae_restrict_of_ae ho.ae_eq_mk.symm),
      ← L2.inner_indicatorConstLp_one hb' (measure_ne_top ρ B),
      ← L2.inner_indicatorConstLp_one hb' (measure_ne_top ρ B)]
    change ⟪w,(sphere μ).starProjection x⟫ = ⟪w,x⟫
    rw [← inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr hw]
  have hzero : ρ B = 0 := by
    by_contra hn
    have hfi : Integrable F ρ := ((Lp.memLp y).integrable (by norm_num)).congr ho.ae_eq_mk
    have ht := setIntegral_gt_gt (mul_nonneg hC.le (norm_nonneg x))
      (f := F) hfi.integrableOn hn
    exact (ht.trans_eq hpres).not_ge
      ((le_abs_self _).trans (event_estimate hC h hb hx))
  have ha : ∀ᵐ ω ∂ρ, ω ∉ B := by
    rw [ae_iff]
    simpa only [not_not,ofPred_mem_eq] using hzero
  filter_upwards [ha,ho.ae_eq_mk] with ω ha' hω
  exact hω.trans_le (not_lt.mp ha')

theorem smooth_inside {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    (hμ : IsSubsequentialScalingLimit ν p a μ) {r : ℝ} (hr : 0 < r) (h₁ : r < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ localSpace μ (inside r),
      ∀ᵐ ω ∂μ.toMeasure, |((sphere μ).starProjection x) ω| ≤ C * ‖x‖ := by
  obtain ⟨C,hC,h⟩ := separated hμ hr h₁
  refine ⟨C,hC,fun x hx => ?_⟩
  have hn := smooth_upper hC h ((localSpace μ (inside r)).neg_mem hx)
  rw [map_neg,norm_neg] at hn
  filter_upwards [smooth_upper hC h hx,hn,Lp.coeFn_neg ((sphere μ).starProjection x)]
    with ω hp hm he
  rw [he] at hm
  exact abs_le.mpr ⟨neg_le.mp hm,hp⟩

end UniqueCFT.Radial
end
