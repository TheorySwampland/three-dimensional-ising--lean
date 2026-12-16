module

public import UniqueCFT.Entropy.Planar.RigidGerm
public import UniqueCFT.Limit.Orbit

/-! On a scale-covariant law, a dilation with the compensating
field normalization is a measure preserving equivalence of fields
and acts simultaneously on every local magnetic record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling.ScaleSample

open MeasureTheory Set QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {r Δ c : ℝ}

def act (hr : 0 < r) (c : ℝ) (ω : TemperedField) : TemperedField :=
  c • ω.comp (dilateTest r hr)

theorem act_apply (hr : 0 < r) (c : ℝ) (ω : TemperedField) (f : RealTest) :
    act hr c ω f = c * ω (dilateTest r hr f) := rfl

theorem act_continuous (hr : 0 < r) (c : ℝ) : Continuous (act hr c) :=
  (continuous_const_smul c).comp
    (ContinuousLinearMap.precomp ℝ (dilateTest r hr) :
      TemperedField →L[ℝ] TemperedField).continuous

def sample (hr : 0 < r) (hc : 0 < c) : TemperedField ≃ᵐ TemperedField where
  toFun := act hr c
  invFun := act (inv_pos.mpr hr) c⁻¹
  left_inv ω := by
    ext f
    rw [act_apply,act_apply,inv_mul_cancel_left₀ hc.ne']
    apply congrArg ω
    ext x
    change f (r⁻¹ • r • x) = f x
    rw [inv_smul_smul₀ hr.ne']
  right_inv ω := by
    ext f
    rw [act_apply,act_apply,mul_inv_cancel_left₀ hc.ne']
    apply congrArg ω
    ext x
    change f (r • r⁻¹ • x) = f x
    rw [smul_inv_smul₀ hr.ne']
  measurable_toFun := (act_continuous _ _).measurable
  measurable_invFun := (act_continuous _ _).measurable

theorem preserving (hs : IsScaleCovariant μ Δ) (hr : 0 < r) :
    MeasurePreserving (sample hr (inv_pos.mpr (Real.rpow_pos_of_pos hr (Δ-3))))
      μ.toMeasure μ.toMeasure := by
  refine ⟨MeasurableEquiv.measurable _,?_⟩
  have hc := Real.rpow_pos_of_pos hr (Δ-3)
  have he := congrArg ProbabilityMeasure.toMeasure (scale_covariant_map hs hr)
  simp only [ProbabilityMeasure.toMeasure_map] at he
  have hm := congrArg (fun m : Measure TemperedField =>
    m.map (fun ω : TemperedField => (r^(Δ-3))⁻¹ • ω)) he
  have ha : Measurable (fun ω : TemperedField => ω.comp (dilateTest r hr)) :=
    (ContinuousLinearMap.precomp ℝ (dilateTest r hr) :
      TemperedField →L[ℝ] TemperedField).continuous.measurable
  simp only [Measure.map_map (continuous_const_smul _).measurable ha,
    Measure.map_map (continuous_const_smul _).measurable (continuous_const_smul _).measurable,
    Function.comp_def,inv_smul_smul₀ hc.ne'] at hm
  exact hm.trans Measure.map_id

def plane (hr : 0 < r) : ℂ ≃L[ℝ] ℂ :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')

def space (hr : 0 < r) : Point 2 ≃L[ℝ] Point 2 :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')

theorem local_act (hr : 0 < r) (c : ℝ) (U : Set (Point 2)) :
    Measurable[localField (space hr ⁻¹' U),localField U] (act hr c) := by
  let _ : MeasurableSpace TemperedField := localField (space hr ⁻¹' U)
  refine measurable_localField fun f hf hU => ?_
  have he : ⇑(dilateTest r hr f) = ⇑f ∘ ⇑(space hr).toHomeomorph := rfl
  have hh : HasCompactSupport ⇑(dilateTest r hr f) := by rw [he]; exact hf.comp_homeomorph _
  have ht : tsupport ⇑(dilateTest r hr f) ⊆ space hr ⁻¹' U := by
    rw [he,tsupport_comp_eq_preimage]
    exact preimage_mono hU
  exact measurable_const.mul (measurable_eval hh ht)

theorem germ (hr : 0 < r) (c : ℝ) (A : Set ℂ) :
    Measurable[localGerm (plane hr ⁻¹' A),localGerm A] (act hr c) := by
  refine measurable_localGerm_of_motion (F := (space hr).toHomeomorph)
    (g := (plane hr).toHomeomorph) (space hr).symm.toContinuousLinearMap.uniformContinuous
    ?_ (local_act hr c) A
  intro z
  change r • planeLift z = planeLift (r • z)
  funext i
  fin_cases i <;> simp [planeLift]

theorem germ_pair (hr : 0 < r) (hc : 0 < c) (A : Set ℂ) :
    Measurable[localGerm (plane hr ⁻¹' A),localGerm A] (sample hr hc) ∧
      Measurable[localGerm A,localGerm (plane hr ⁻¹' A)] (sample hr hc).symm := by
  refine ⟨germ hr c A,?_⟩
  have hg := germ (inv_pos.mpr hr) c⁻¹ (plane hr ⁻¹' A)
  have he : plane (inv_pos.mpr hr) ⁻¹' (plane hr ⁻¹' A) = A := by
    ext z
    change r • r⁻¹ • z ∈ A ↔ z ∈ A
    rw [smul_inv_smul₀ hr.ne']
  rw [he] at hg
  exact hg

end UniqueCFT.Coupling.ScaleSample
end
