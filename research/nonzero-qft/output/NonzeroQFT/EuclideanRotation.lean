module

public import NonzeroQFT.EuclideanTranslationTest
public import NonzeroQFT.OSAnalysis
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Reduction of Euclidean moment defects to translations, central inversion, and rotations. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom Filter MeasureTheory
open scoped Topology

/-- The lattice moment defect tends to zero for every fixed proper rotation. -/
def VanishingRotationDefect (ν : ProbabilityMeasure SpinConfiguration) (p : NormalizationProbe)
    (a : ℕ → ℝ) : Prop :=
  ∀ n (Q : Matrix (Fin 3) (Fin 3) ℝ), Q.transpose * Q = 1 → Q.det = 1 →
    ∀ f g : Test 2 n, (∀ x, g x = f (fun i => Q.mulVec (x i))) →
      Tendsto (fun j => cutoffJointMoment ν p (a j) n g - cutoffJointMoment ν p (a j) n f)
        atTop (𝓝 0)

/-- The lattice moment defect tends to zero for every fixed continuum translation. -/
def VanishingTranslationDefect (ν : ProbabilityMeasure SpinConfiguration) (p : NormalizationProbe)
    (a : ℕ → ℝ) : Prop :=
  ∀ n (v : Point 2) (f g : Test 2 n), (∀ x, g x = f (fun i => x i + v)) →
    Tendsto (fun j => cutoffJointMoment ν p (a j) n g - cutoffJointMoment ν p (a j) n f)
      atTop (𝓝 0)

/-- The lattice moment defect tends to zero for simultaneous inversion of all positions. -/
def VanishingCentralInversionDefect (ν : ProbabilityMeasure SpinConfiguration)
    (p : NormalizationProbe) (a : ℕ → ℝ) : Prop :=
  ∀ n (f g : Test 2 n), (∀ x, g x = f (-x)) →
    Tendsto (fun j => cutoffJointMoment ν p (a j) n g - cutoffJointMoment ν p (a j) n f)
      atTop (𝓝 0)

/-- A vanishing rotation defect persists on a further subsequence. -/
theorem VanishingRotationDefect.subsequence {ν : ProbabilityMeasure SpinConfiguration}
    {p : NormalizationProbe} {a : ℕ → ℝ} {k : ℕ → ℕ}
    (h : VanishingRotationDefect ν p a) (hk : StrictMono k) :
    VanishingRotationDefect ν p (a ∘ k) := by
  intro n Q hQ hdet f g hfg
  exact (h n Q hQ hdet f g hfg).comp hk.tendsto_atTop

private def invertTest {n : ℕ} (f : Test 2 n) : Test 2 n :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) f

@[simp] private theorem invertTest_apply {n : ℕ} (f : Test 2 n) (x : Config 2 n) :
    invertTest f x = f (-x) := rfl

/-- In three dimensions, every orthogonal map of determinant `-1` is a proper rotation
composed with central inversion. Adding the translation gives an arbitrary Euclidean motion. -/
theorem VanishingRotationDefect.euclidean {ν : ProbabilityMeasure SpinConfiguration}
    {p : NormalizationProbe} {a : ℕ → ℝ} (hrot : VanishingRotationDefect ν p a)
    (htrans : VanishingTranslationDefect ν p a) (hinv : VanishingCentralInversionDefect ν p a) :
    VanishingEuclideanDefect ν p a := by
  intro n Q v hQ f g hfg
  let fshift := translateTest v f
  have hshift := htrans n v f fshift (translateTest_apply v f)
  have hlinear : ∀ x, g x = fshift (fun i => Q.mulVec (x i)) := by
    intro x
    simpa only [fshift, translateTest_apply] using hfg x
  have hdet_sq : Q.det * Q.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using
      congrArg Matrix.det hQ
  have hortho : Tendsto
      (fun j => cutoffJointMoment ν p (a j) n g - cutoffJointMoment ν p (a j) n fshift)
      atTop (𝓝 0) := by
    rcases mul_self_eq_one_iff.mp hdet_sq with h | h
    · exact hrot n Q hQ h fshift g hlinear
    · have hnegQ : (-Q).transpose * (-Q) = 1 := by simpa using hQ
      have hnegdet : (-Q).det = 1 := by norm_num [Matrix.det_neg, h]
      have hproper : ∀ x, g x = invertTest fshift (fun i => (-Q).mulVec (x i)) := by
        intro x
        simpa only [invertTest_apply, Matrix.neg_mulVec, Pi.neg_def, neg_neg] using hlinear x
      have hp := hrot n (-Q) hnegQ hnegdet (invertTest fshift) g hproper
      have hi := hinv n fshift (invertTest fshift) (invertTest_apply fshift)
      simpa only [sub_add_sub_cancel, add_zero] using hp.add hi
  simpa only [sub_add_sub_cancel, add_zero] using hortho.add hshift

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
