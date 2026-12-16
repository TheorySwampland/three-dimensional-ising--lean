module

public import UniqueCFT.Field.Spectrum.PositiveForm
public import UniqueCFT.Field.Coupling.RigidLaw
public import UniqueCFT.Analysis.Coupling.Pullback

/-! Euclidean reflection in the time-zero plane on field samples and
on square-integrable functions. The original field law is invariant
because this is the pullback by an orthogonal matrix. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open MeasureTheory Coupling QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

def timeMirror : Rigid where
  Q := Matrix.diagonal ![-1,1,1]
  orthogonal := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    have he : (fun i : Fin 3 => ![-1,1,1] i * (![-1,1,1] : Fin 3 → ℝ) i) = 1 := by
      ext i
      fin_cases i <;> norm_num
    rw [he]
    exact Matrix.diagonal_one
  shift := 0

theorem timeMirror_apply (x : Point 2) :
    timeMirror.motion x = QFTInfra.OsterwalderSchraderAxiom.timeReflection 2 x := by
  rw [Rigid.motion_apply]
  ext i
  fin_cases i <;>
    simp [timeMirror, Matrix.mulVec_diagonal, QFTInfra.OsterwalderSchraderAxiom.timeReflection]

theorem timeMirror_eval (ω : TemperedField) (f : RealTest) :
    timeMirror.sample ω f = ω (reflectTest f) := by
  rw [Rigid.sample_apply]
  apply congrArg ω
  apply SchwartzMap.ext
  intro x
  rw [Rigid.pull_apply, timeMirror_apply, reflectTest_apply]

theorem timeMirror_involutive : Function.Involutive timeMirror.sample := by
  intro ω
  ext f
  rw [timeMirror_eval, timeMirror_eval]
  apply congrArg ω
  apply SchwartzMap.ext
  intro x
  rw [reflectTest_apply, reflectTest_apply]
  apply congrArg f
  ext i
  by_cases hi : i = 0 <;> simp [QFTInfra.OsterwalderSchraderAxiom.timeReflection,hi]

def negativeTime : Set (Point 2) := {x | x 0 < 0}

theorem timeMirror_pos : timeMirror.motion ⁻¹' positiveTime = negativeTime := by
  ext x
  simp [timeMirror_apply, positiveTime, negativeTime, QFTInfra.OsterwalderSchraderAxiom.timeReflection]

theorem timeMirror_neg : timeMirror.motion ⁻¹' negativeTime = positiveTime := by
  ext x
  simp [timeMirror_apply, positiveTime, negativeTime, QFTInfra.OsterwalderSchraderAxiom.timeReflection]

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} (hμ : IsSubsequentialScalingLimit ν p a μ)

def reflectLp (hμ : IsSubsequentialScalingLimit ν p a μ) : Lp ℝ 2 μ.toMeasure →ₗᵢ[ℝ] Lp ℝ 2 μ.toMeasure :=
  Lp.compMeasurePreservingₗᵢ ℝ timeMirror.sample (timeMirror.preserving hμ)

theorem reflectLp_twice (v : Lp ℝ 2 μ.toMeasure) : reflectLp hμ (reflectLp hμ v) = v := by
  apply Lp.ext
  let hr := timeMirror.preserving hμ
  refine (Lp.coeFn_compMeasurePreserving (reflectLp hμ v) hr).trans ?_
  refine (hr.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving v hr)).trans ?_
  exact Filter.Eventually.of_forall fun ω => congrArg v (timeMirror_involutive ω)

theorem reflectLp_pos {v : Lp ℝ 2 μ.toMeasure}
    (hv : v ∈ lpMeas ℝ ℝ (localField positiveTime) 2 μ.toMeasure) :
    reflectLp hμ v ∈ lpMeas ℝ ℝ (localField negativeTime) 2 μ.toMeasure := by
  rw [← timeMirror_pos]
  exact pullback_local (timeMirror.preserving hμ) (timeMirror.sample_local _) hv

theorem reflectLp_neg {v : Lp ℝ 2 μ.toMeasure}
    (hv : v ∈ lpMeas ℝ ℝ (localField negativeTime) 2 μ.toMeasure) :
    reflectLp hμ v ∈ lpMeas ℝ ℝ (localField positiveTime) 2 μ.toMeasure := by
  rw [← timeMirror_neg]
  exact pullback_local (timeMirror.preserving hμ) (timeMirror.sample_local _) hv

end UniqueCFT.GNS.Spectrum.Wick
end
