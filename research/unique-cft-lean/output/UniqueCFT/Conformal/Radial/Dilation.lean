module

public import UniqueCFT.Conformal.Radial.Space
public import UniqueCFT.Conformal.Spectrum.Dilation
public import UniqueCFT.Field.Coupling.ShiftLp
public import UniqueCFT.Limit.Orbit
import IsingI.Compose

/-! The dilation representation on magnetic samples. Positive time
moves a vector supported in the unit ball into the concentric ball
of radius exp(-t). The action is defined for all real parameters. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Coupling MeasureTheory Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (exp exp_pos)
open Diamond (scaleTest scaleTest_dilation scaleTest_add)

def sample (Δ t : ℝ) : TemperedField →L[ℝ] TemperedField :=
  (exp t ^ (Δ-3))⁻¹ • ContinuousLinearMap.precomp ℝ (dilateTest (exp t) (exp_pos _))

theorem sample_apply (Δ t : ℝ) (ω : TemperedField) (f : RealTest) :
    sample Δ t ω f = ω (scaleTest Δ (-t) f) := by
  rw [scaleTest_dilation,neg_neg,map_smul]
  rfl

@[simp] theorem sample_zero (Δ : ℝ) (ω : TemperedField) : sample Δ 0 ω = ω := by
  ext f
  simp only [sample_apply,neg_zero,Diamond.scaleTest_zero]

theorem sample_add (Δ s t : ℝ) (ω : TemperedField) :
    sample Δ (s+t) ω = sample Δ t (sample Δ s ω) := by
  ext f
  rw [sample_apply,sample_apply,sample_apply,neg_add,scaleTest_add]
  rfl

theorem sample_local (Δ t : ℝ) (U : Set (Point 2)) :
    Measurable[localField ((fun x => exp (-t) • x) '' U), localField U] (sample Δ t) := by
  let _ : MeasurableSpace TemperedField := localField ((fun x => exp (-t) • x) '' U)
  refine measurable_localField fun f hf hu => ?_
  simp only [sample_apply]
  have h := (GNS.Spectrum.Edge.supported_scaleTest Δ (-t) U f).mp ⟨hf,hu⟩
  exact measurable_eval h.1 h.2

variable {μ : FieldLaw} {Δ : ℝ} (hs : IsScaleCovariant μ Δ)

include hs in
theorem sample_preserving (t : ℝ) : MeasurePreserving (sample Δ t) μ.toMeasure μ.toMeasure := by
  let r := exp t
  let T := dilateTest r (exp_pos t)
  have hn := Real.rpow_pos_of_pos (exp_pos t) (Δ-3)
  refine ⟨(sample Δ t).continuous.measurable,?_⟩
  have he := congrArg ProbabilityMeasure.toMeasure (scale_covariant_map hs (exp_pos t))
  simp only [ProbabilityMeasure.toMeasure_map] at he
  change μ.toMeasure.map ((fun ω : TemperedField => (r ^ (Δ-3))⁻¹ • ω) ∘
    (fun ω : TemperedField => ω.comp T)) = _
  rw [← Measure.map_map (continuous_const_smul _).measurable
    (IsingI.continuous_comp_right T).measurable, he,
    Measure.map_map (continuous_const_smul _).measurable (continuous_const_smul _).measurable]
  simp only [Function.comp_def,r,inv_smul_smul₀ hn.ne']
  exact Measure.map_id

def move (t : ℝ) : Ambient μ →ₗᵢ[ℝ] Ambient μ :=
  Lp.compMeasurePreservingₗᵢ ℝ (sample Δ t) (sample_preserving hs t)

theorem move_ae (t : ℝ) (x : Ambient μ) :
    move hs t x =ᵐ[μ.toMeasure] x ∘ (sample Δ t) :=
  Lp.coeFn_compMeasurePreserving x (sample_preserving hs t)

@[simp] theorem move_zero (x : Ambient μ) : move hs 0 x = x := by
  apply Lp.ext
  exact (move_ae hs 0 x).trans (Eventually.of_forall fun ω => congrArg x (sample_zero _ ω))

theorem move_add (s t : ℝ) (x : Ambient μ) :
    move hs (s+t) x = move hs s (move hs t x) := by
  symm
  apply Lp.ext
  refine ((move_ae hs s _).trans ((sample_preserving hs s).quasiMeasurePreserving.ae_eq_comp
    (move_ae hs t x))).trans (EventuallyEq.trans ?_ (move_ae hs (s+t) x).symm)
  exact Eventually.of_forall fun ω => congrArg x (sample_add _ _ _ ω).symm

theorem move_local (t : ℝ) {U : Set (Point 2)} {x : Ambient μ} (hx : x ∈ localSpace μ U) :
    move hs t x ∈ localSpace μ ((fun p => exp (-t) • p) '' U) :=
  pullback_local (sample_preserving hs t) (sample_local Δ t U) hx

end UniqueCFT.Radial
end
