module

public import StressTensor.Primary.Rotation.Dilation
import UniqueCFT.Field.Coupling.RigidLaw
import UniqueCFT.Limit.TestChange
import UniqueCFT.Analysis.HarmonicProfile
import StressTensor.TwoPoint.Geometry
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! A skew first jet is integrated to an orthogonal flow. The same sign
in the pullback and the velocity is obtained using exp(−tA). -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary.Rotation

open Filter Matrix MeasureTheory QFTInfra.Foundation UniqueCFT
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Local
open scoped Topology ContDiff

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {M : ℕ} {f g : RealTest} {A : Tensor}

open Coupling (Rigid)

theorem rigid_cosine (h : IsMagneticCFTLimit ν z μ R Δ) (U : Rigid) (f : RealTest) :
    fieldCosine μ (U.pull f) = fieldCosine μ f := by
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  obtain ⟨c,hc,hs⟩ := exists_full_scaling_limit_of_weak h.1.1 h.2.1.nonzero p
  obtain ⟨a,_,ha,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let η := μ.map (fun φ => c • φ)
  have hu : MeasurePreserving (fun φ => c • φ) μ.toMeasure η.toMeasure :=
    ⟨(continuous_const_smul _).measurable,rfl⟩
  have hv : MeasurePreserving (fun φ => c⁻¹ • φ) η.toMeasure μ.toMeasure := by
    refine ⟨(continuous_const_smul _).measurable, ?_⟩
    rw [← hu.map_eq, Measure.map_map (continuous_const_smul _).measurable hu.measurable]
    simp only [Function.comp_def, inv_smul_smul₀ hc.ne']
    exact Measure.map_id
  have hp := U.preserving (ν := ν) (hs.isSubsequentialScalingLimit (a := a) ⟨ha,ht⟩)
  have hm : MeasurePreserving U.sample μ.toMeasure μ.toMeasure := by
    have he : (fun φ => c⁻¹ • U.sample (c • φ)) = U.sample := by
      funext φ
      ext g
      simp [Rigid.sample_apply,inv_mul_cancel_left₀ hc.ne']
    exact he ▸ hv.comp (hp.comp hu)
  have hg : Measurable (fun φ : TemperedField => Real.cos (φ f)) :=
    (Real.continuous_cos.comp (continuous_eval_const f)).measurable
  rw [fieldCosine_eq_integral,fieldCosine_eq_integral]
  exact ((integral_map hm.measurable.aemeasurable hg.aestronglyMeasurable).symm.trans
    (by rw [hm.map_eq]))

open scoped Matrix.Norms.Operator
open NormedSpace (exp)

private def action : Tensor →L[ℝ] Point 2 →L[ℝ] Point 2 :=
  LinearMap.toContinuousLinearMap {
    toFun A := A.toLin'.toContinuousLinearMap
    map_add' A B := by ext x i; exact congrFun (Matrix.add_mulVec A B x) i
    map_smul' c A := by ext x i; exact congrFun (Matrix.smul_mulVec c A x) i
  }

private theorem orthogonal (hA : A.transpose = -A) (t : ℝ) :
    (exp (t • -A)).transpose * exp (t • -A) = 1 := by
  rw [← Matrix.exp_transpose,transpose_smul,transpose_neg,hA,smul_neg t (-A),
    ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • -A)).neg_left,neg_add_cancel,
    NormedSpace.exp_zero]

private def motion (hA : A.transpose = -A) (t : ℝ) : Rigid :=
  ⟨exp (t • -A),orthogonal hA t,0⟩

private theorem motion_apply (hA : A.transpose = -A) (t : ℝ) (x : Point 2) :
    (motion hA t).motion x = action (exp (t • -A)) x := by
  rw [Rigid.motion_apply, motion,add_zero]
  rfl

private theorem origin (hA : A.transpose = -A) (x : Point 2) : (motion hA 0).motion x = x := by
  simp only [Rigid.motion_apply, motion,zero_smul,NormedSpace.exp_zero,Matrix.one_mulVec,add_zero]

private theorem motion_deriv (hA : A.transpose = -A) (x : Point 2) :
    HasDerivAt (fun t => (motion hA t).motion x) (-(A.mulVec x)) 0 := by
  let L := (ContinuousLinearMap.apply ℝ (Point 2) x).comp action
  have hd : HasDerivAt (fun t : ℝ => exp (t • -A)) (-A) 0 := by
    exact (hasDerivAt_exp_smul_const (-A) (0:ℝ)).congr_deriv (by simp)
  have he : L (-A) = -A.mulVec x := Matrix.neg_mulVec x A
  simp only [motion_apply]
  exact ((L.hasFDerivAt).comp_hasDerivAt 0 hd).congr_deriv he

private theorem motion_smooth (hA : A.transpose = -A) :
    ContDiff ℝ 1 (fun q : ℝ × Point 2 => (motion hA q.1).motion q.2) := by
  have he : ContDiff ℝ 1 (exp : Tensor → Tensor) := by
    apply AnalyticOnNhd.contDiff
    exact fun x _ => NormedSpace.exp_analytic x
  have hm : ContDiff ℝ 1 (fun q : ℝ × Point 2 => q.1 • (-A)) :=
    contDiff_fst.smul contDiff_const
  simp only [motion_apply]
  exact (action.contDiff.comp (he.comp hm)).clm_apply contDiff_snd

theorem pairing_skew (h : IsMagneticCFTLimit ν z μ R Δ)
    (hf : tsupport (f : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M:ℝ)}) (hA : A.transpose = -A) :
    Fourier.pairing μ f (wardTest 0 (Fourier.field M A) f + (0:ℝ) • f) = 0 := by
  have hc : Continuous (radius : Point 2 → ℝ) := by unfold radius; fun_prop
  obtain ⟨r,hr⟩ := (Fourier.compact hf).isCompact.exists_bound_of_continuousOn hc.continuousOn
  refine pairing_zero (P := fun t => (motion hA t).pull f) h.1 ?_ ?_ ?_
    (r := |r|+1) (by positivity) ?_ (fun _ => rigid_cosine h _ _)
  · simp only [Rigid.pull_apply]
    exact (f.smooth 1).comp (motion_smooth hA)
  · ext x
    rw [Rigid.pull_apply,origin]
  · intro x
    have hd := (f.differentiable _).hasFDerivAt.comp_hasDerivAt 0 (motion_deriv hA x)
    simpa only [Rigid.pull_apply,Function.comp_def,field_ward hf,trace_skew hA,
      sub_self,zero_mul,add_zero,origin,map_neg] using hd
  refine Eventually.of_forall fun t x hx => ?_
  rw [Rigid.pull_apply]
  by_contra hn
  have hb := hr _ (subset_tsupport _ hn)
  rw [Rigid.motion_apply,motion,add_zero,TwoPoint.radius_mulVec (orthogonal hA t),
    Real.norm_eq_abs] at hb
  have hl := (norm_le_euclidean_radius x).trans ((le_abs_self _).trans hb)
  linarith only [hx,hl,le_abs_self r]

end StressTensor.Primary.Rotation
end
