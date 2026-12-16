module

public import UniqueCFT.Entropy.Planar.RigidGerm
public import Mathlib.Analysis.Complex.Isometry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Rigid covariance on the actual time-zero germ

Every oriented plane motion extends to a three-dimensional rigid motion
fixing the time coordinate. The same field transformation works for
every region, including unbounded regions and the full plane.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

/-- The spatial block of the orthogonal matrix is complex multiplication
by the given unit complex number. -/
def planeMatrix (a : Circle) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, (a : ℂ).re, -(a : ℂ).im; 0, (a : ℂ).im, (a : ℂ).re]

theorem planeMatrix_orthogonal (a : Circle) :
    (planeMatrix a).transpose * planeMatrix a = 1 := by
  have h : (a : ℂ).re * (a : ℂ).re + (a : ℂ).im * (a : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, Circle.norm_coe, one_pow]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, planeMatrix, Fin.sum_univ_succ] <;> linarith

def planeMotion (a : Circle) (v : ℂ) : ℂ ≃ₜ ℂ :=
  (rotation a).toHomeomorph.trans (Homeomorph.subRight v)

def planeRigid (a : Circle) (v : ℂ) : Rigid :=
  ⟨planeMatrix a, planeMatrix_orthogonal a, -planeLift v⟩

theorem planeRigid_lift (a : Circle) (v z : ℂ) :
    (planeRigid a v).motion (planeLift z) = planeLift (planeMotion a v z) := by
  rw [Rigid.motion_apply]
  change (planeMatrix a).mulVec (planeLift z) + -planeLift v = planeLift (rotation a z - v)
  funext i
  fin_cases i <;>
    simp [planeLift, planeMatrix, rotation_apply, Complex.mul_re, Complex.mul_im] <;> ring

/-- A single equivalence transports all the planar sigma algebras and
preserves the prescribed subsequential law exactly. -/
theorem exists_rigid_germ {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    {μ : FieldLaw} (hμ : IsSubsequentialScalingLimit ν p mesh μ) (a : Circle) (v : ℂ) :
    ∃ φ : TemperedField ≃ᵐ TemperedField,
      MeasurePreserving φ μ.toMeasure μ.toMeasure ∧ ∀ A : Set ℂ,
        Measurable[localGerm ((fun z => rotation a z - v) ⁻¹' A), localGerm A] φ ∧
        Measurable[localGerm A, localGerm ((fun z => rotation a z - v) ⁻¹' A)] φ.symm :=
  ⟨(planeRigid a v).sample, (planeRigid a v).preserving hμ,
    (planeRigid a v).germ (planeMotion a v) (planeRigid_lift a v)⟩

end UniqueCFT.Coupling

end
