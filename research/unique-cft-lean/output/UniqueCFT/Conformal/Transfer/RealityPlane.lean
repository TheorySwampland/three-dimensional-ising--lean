module

public import UniqueCFT.Conformal.Transfer.RealityRecord
import Mathlib.Tactic.Ring

/-! The fixed vectors of the plane conjugation are precisely the
complexifications of real plane readings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior

open MeasureTheory Entropy Kosaki Planar PulseWord.Algebra QFTModel.Ising3D
open Coupling (globalGerm)
open scoped ComplexConjugate

variable {μ : FieldLaw}

def planeConjugation (μ : FieldLaw) : Conjugation (Space globalGerm μ.toMeasure) :=
  recordConjugation globalGerm μ.toMeasure

theorem planeConjugation_ae (x : Space globalGerm μ.toMeasure) :
    ((planeConjugation μ).act x).val =ᵐ[μ.toMeasure] fun ω => conj (x.val ω) :=
  conjugate_ae x

theorem planeConjugation_lift (x : Single.Plane μ) :
    (planeConjugation μ).act ((magnetic μ).lift x) = (magnetic μ).lift x := by
  apply Planar.eq_of_ae
  filter_upwards [planeConjugation_ae ((magnetic μ).lift x), magnetic_ae x] with ω h₁ h₂
  rw [h₁,h₂,Complex.conj_ofReal]

theorem planeConjugation_vacuum (μ : FieldLaw) :
    (planeConjugation μ).act (vacuum globalGerm μ.toMeasure) = vacuum globalGerm μ.toMeasure := by
  rw [← magnetic_vacuum,planeConjugation_lift]

theorem planeConjugation_add (x : Space globalGerm μ.toMeasure) :
    ((planeConjugation μ).act x).val + x.val = (2 : ℝ) • complexVector (realPart x.val) := by
  rw [two_smul ℝ]
  apply Lp.ext
  filter_upwards [planeConjugation_ae x, Complex.reCLM.coeFn_compLp x.val,
    Complex.ofRealCLM.coeFn_compLp (realPart x.val),
    Lp.coeFn_add ((planeConjugation μ).act x).val x.val,
    Lp.coeFn_add (complexVector (realPart x.val)) (complexVector (realPart x.val))]
    with ω h₁ h₂ h₃ h₄ h₅
  refine h₄.trans (Eq.trans ?_ h₅.symm)
  change ((planeConjugation μ).act x).val ω + x.val ω =
    Complex.ofRealCLM.compLp (realPart x.val) ω + Complex.ofRealCLM.compLp (realPart x.val) ω
  rw [h₁,h₃,Complex.ofRealCLM_apply,show realPart x.val ω = _ from h₂,Complex.reCLM_apply]
  apply Complex.ext <;> simp

theorem planeConjugation_average (x : Space globalGerm μ.toMeasure) :
    (2 : ℝ)⁻¹ • (((planeConjugation μ).act x).val + x.val) = complexVector (realPart x.val) := by
  rw [planeConjugation_add,inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

theorem complexVector_of_fixed {x : Space globalGerm μ.toMeasure}
    (h : (planeConjugation μ).act x = x) :
    complexVector (realPart x.val) = x.val := by
  rw [← planeConjugation_average,h,← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

theorem planeConjugation_fixed {x : Space globalGerm μ.toMeasure}
    (h : complexVector (realPart x.val) = x.val) :
    (planeConjugation μ).act x = x := by
  apply Subtype.ext
  apply add_right_cancel (b := x.val)
  rw [planeConjugation_add,h,two_smul]

end UniqueCFT.StripWindow.Interior
end
