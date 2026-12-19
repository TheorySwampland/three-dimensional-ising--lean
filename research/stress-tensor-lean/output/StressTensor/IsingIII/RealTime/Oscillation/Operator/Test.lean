module

public import StressTensor.IsingIII.RealTime.Oscillation.Operator.Main

/-! Complex-linearity and Schwartz continuity of each projected operator.
Pointwise reciprocity of the two cuts yields the adjoint identity after
conjugating the test. Real test functions require no change of test. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Oscillation

open MeasureTheory Filter
open scoped ContDiff InnerProductSpace
open QFTInfra.Foundation UniqueCFT.Diamond UniqueCFT.Diamond.Domain.Magnetic
open Plane (Place)
open scoped SchwartzMap
open UniqueCFT.GNS.Spectrum
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {K : ℝ}
open scoped ComplexConjugate

variable (hU : PositiveSpectrum U) (i l : ℕ) (A : Place → E →L[ℂ] E)
    (ha : ∀ x, Continuous (fun y => A y x)) (hb : ∀ y, ‖A y‖ ≤ K)

theorem operator_add (f g : 𝓢(Point 2, ℂ)) :
    operator hU i l A ha hb (f + g) =
      operator hU i l A ha hb f + operator hU i l A ha hb g := by
  ext z
  rw [add_apply, operator_apply, operator_apply, operator_apply,
    ← integral_add (trajectory_integrable U i l A ha hb f z)
      (trajectory_integrable U i l A ha hb g z)]
  simp only [trajectory, add_apply, add_smul]

theorem operator_smul (c : ℂ) (f : 𝓢(Point 2, ℂ)) :
    operator hU i l A ha hb (c • f) = c • operator hU i l A ha hb f := by
  ext z
  rw [smul_apply, operator_apply, operator_apply]
  simp only [trajectory, smul_apply, smul_eq_mul, mul_smul, integral_smul]

/-- A bounded-operator-valued distribution for every fixed band pair. -/
def operatorCLM : 𝓢(Point 2, ℂ) →L[ℂ] (E →L[ℂ] E) := by
  let L : 𝓢(Point 2, ℂ) →ₗ[ℂ] (E →L[ℂ] E) :=
    { toFun := operator hU i l A ha hb
      map_add' := operator_add hU i l A ha hb
      map_smul' := operator_smul hU i l A ha hb }
  refine ⟨L, continuous_of_continuousAt_zero L ?_⟩
  change Tendsto L (𝓝 0) (𝓝 (L 0))
  rw [map_zero]
  have ht := (((continuous_testSize (F := ℂ) 0).tendsto 0).const_mul (decayCost 0)).mul_const K
  refine squeeze_zero_norm (a := fun f => decayCost 0 * testSize 0 f * K)
    (fun f => ?_) (by simpa using ht)
  simpa only [pow_zero, div_one] using! operator_norm hU i l A ha hb f 0

theorem operatorCLM_apply (f : 𝓢(Point 2, ℂ)) :
    operatorCLM hU i l A ha hb f = operator hU i l A ha hb f := rfl

theorem operator_continuous : Continuous (operator hU i l A ha hb) :=
  (operatorCLM hU i l A ha hb).continuous

def complexify : 𝓢(Point 2, ℝ) →L[ℝ] 𝓢(Point 2, ℂ) :=
  SchwartzMap.postcompCLM Complex.ofRealCLM

theorem complexify_apply (f : 𝓢(Point 2, ℝ)) (q : Point 2) :
    complexify f q = (f q : ℂ) := rfl

def conjugate : 𝓢(Point 2, ℂ) →L[ℝ] 𝓢(Point 2, ℂ) :=
  SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap

theorem conjugate_apply (f : 𝓢(Point 2, ℂ)) (q : Point 2) :
    conjugate f q = conj (f q) := rfl

theorem conjugate_complexify (f : 𝓢(Point 2, ℝ)) : conjugate (complexify f) = complexify f := by
  ext q
  simp only [conjugate_apply, complexify_apply, Complex.conj_ofReal]

variable {K' : ℝ} (A' : Place → E →L[ℂ] E)
    (ha' : ∀ x, Continuous (fun y => A' y x)) (hb' : ∀ y, ‖A' y‖ ≤ K')
    (hA : ∀ y x z, ⟪x, A y z⟫_ℂ = ⟪A' y x, z⟫_ℂ)

include hA

theorem operator_hermitian {f g : 𝓢(Point 2, ℂ)} (hg : ∀ q, g q = conj (f q)) (x z : E) :
    ⟪x, operator hU i l A ha hb f z⟫_ℂ = ⟪operator hU l i A' ha' hb' g x, z⟫_ℂ := by
  rw [← inner_conj_symm _ z, operator_inner, operator_inner, ← integral_conj]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only
  rw [← integral_conj]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  dsimp only
  rw [map_mul, hg, starRingEnd_self_apply, inner_conj_symm, hA]

theorem operator_adjoint (f : 𝓢(Point 2, ℂ)) :
    (operator hU i l A ha hb f).adjoint = operator hU l i A' ha' hb' (conjugate f) := by
  ext x
  apply ext_inner_right ℂ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact operator_hermitian hU i l A ha hb A' ha' hb' hA (conjugate_apply f) x z

theorem operator_real (f : 𝓢(Point 2, ℝ)) (x z : E) :
    ⟪x, operator hU i l A ha hb (complexify f) z⟫_ℂ =
      ⟪operator hU l i A' ha' hb' (complexify f) x, z⟫_ℂ :=
  operator_hermitian hU i l A ha hb A' ha' hb' hA
    (fun q => (Complex.conj_ofReal (f q)).symm) x z

end StressTensor.IsingIII.RealTime.Oscillation
end
