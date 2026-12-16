module

public import UniqueCFT.Conformal.Spectrum.ReflectionTube
import Mathlib.Tactic.FinCases

/-! Spatial parity in the vertical direction of the reconstructed
net. This uses the full orthogonal invariance of the Schwinger family
and uniqueness of its Wick partner, including improper transformations
which do not follow from connected Lorentz covariance. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.RailParity

open MeasureTheory Filter QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom QFTInfra.WickRotationReconstruction
open QFTInfra.OsterwalderSchraderAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Edge

variable {n : ℕ} {μ : FieldLaw} {E : OS 2 E2.InteriorPositiveTime E4.Schwartz}
    {R : WightmanFamily 2}

def test (f : Test 2 n) : Test 2 n :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (joint spaceSign n) f

theorem test_apply (f : Test 2 n) (x : Config 2 n) : test f x = f (joint spaceSign n x) := rfl

def flatTest (f : ZeroTest 2 n) : ZeroTest 2 n := by
  refine ⟨test f.val,?_⟩
  intro k x hx
  have hx' : joint spaceSign n x ∈ coincidenceLocus 2 n := by
    obtain ⟨i,j,hij,he⟩ := hx
    exact ⟨i,j,hij,congrArg (signed spaceSign) he⟩
  change iteratedFDeriv ℝ k ((f.val : Config 2 n → ℂ) ∘
    (joint spaceSign n).toContinuousLinearMap) x = 0
  erw [(joint spaceSign n).toContinuousLinearMap.iteratedFDeriv_comp_right
    (x := x) (i := k) (f.val.smooth k) le_rfl]
  rw [show (joint spaceSign n).toContinuousLinearMap x = joint spaceSign n x from rfl,
    f.property k _ hx']
  ext
  simp

def matrix : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1,-1,1]

theorem orthogonal : matrix.transpose * matrix = 1 := by
  rw [matrix,Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal]
  have he : (fun i : Fin 3 => ![1,-1,1] i * (![1,-1,1] : Fin 3 → ℝ) i) = 1 := by
    ext i
    fin_cases i <;> norm_num
  rw [he]
  exact Matrix.diagonal_one

theorem schwinger (h : IsSchwingerFamilyOf μ E) (f : ZeroTest 2 n) :
    E.S n (flatTest f) = E.S n f := by
  obtain ⟨M,_,he,hm,_⟩ := h
  rw [hm,hm]
  apply he n matrix 0 orthogonal
  intro x
  change f.val (joint spaceSign _ x) = _
  apply congrArg f.val
  ext i j
  fin_cases j <;> simp [joint_apply,signed_apply,spaceSign,matrix,Matrix.mulVec_diagonal]

theorem future {x : Point 2} (hx : x ∈ openFutureCone 2) :
    signed spaceSign x ∈ openFutureCone 2 := by
  refine ⟨by simpa [signed_apply,spaceSign] using hx.1, ?_⟩
  simpa [square_eq,Fin.sum_univ_two,signed_apply,spaceSign] using hx.2

theorem forward {y : Config 2 n} (hy : ForwardDirection y) :
    ForwardDirection (joint spaceSign n y) := by
  intro i
  have h := hy i
  dsimp only [joint_apply] at h ⊢
  split <;> rename_i hi
  · rw [ite_eq_left hi] at h
    simpa only [sub_zero] using future h
  · rw [ite_eq_right hi] at h
    rw [← map_sub]
    exact future h

def complex (z : ComplexConfig 2 n) : ComplexConfig 2 n :=
  fun i j => if spaceSign j then -z i j else z i j

theorem differentiable : Differentiable ℂ (complex (n := n)) := by
  apply differentiable_pi.mpr
  intro i
  apply differentiable_pi.mpr
  intro j
  fin_cases j <;> simp [complex,spaceSign] <;> fun_prop

theorem tube {z : ComplexConfig 2 n} (hz : z ∈ forwardTube 2 n) :
    complex z ∈ forwardTube 2 n := by
  change ForwardDirection (fun i j => (complex z i j).im)
  have he : (fun i j => (complex z i j).im) =
      joint spaceSign n (fun i j => (z i j).im) := by
    funext i j
    fin_cases j <;> simp [complex,spaceSign,joint_apply,signed_apply]
  rw [he]
  exact forward hz

theorem integral (f : Test 2 n) (G : Config 2 n → ℂ) :
    (∫ x, G (joint spaceSign n x) * f x) = ∫ x, G x * test f x := by
  have hm := (joint spaceSign n).toHomeomorph.measurableEmbedding
  rw [← (joint_volume spaceSign n).integral_comp hm (fun x => G x * test f x)]
  simp only [test_apply,joint_twice]

theorem pair (he : IsSchwingerFamilyOf μ E) (hw : IsWickPair E.S R.W) :
    IsWickPair E.S (fun k f => R.W k (test f)) := by
  intro k
  obtain ⟨F,hf,hb,hv⟩ := hw k
  refine ⟨F ∘ complex,hf.comp differentiable.differentiableOn (fun _ hz => tube hz),?_,?_⟩
  · intro f η hη
    refine (hb (test f) _ (forward hη)).congr fun ε => ?_
    have ha (x : Config 2 k) : complex (approach x η ε) =
        approach (joint spaceSign k x) (joint spaceSign k η) ε := by
      funext i j
      fin_cases j <;> simp [complex,spaceSign,joint_apply,signed_apply,approach]
      ring
    simp only [Function.comp_apply,ha]
    exact (integral f (fun x => F (approach x (joint spaceSign k η) ε))).symm
  · intro f
    have ha (x : Config 2 k) : complex (wickRotate x) = wickRotate (joint spaceSign k x) := by
      funext i j
      fin_cases j <;> simp [complex,spaceSign,joint_apply,signed_apply,wickRotate]
    rw [← schwinger he f,hv]
    simp only [Function.comp_apply,ha]
    exact (integral f.val (fun x => F (wickRotate x))).symm

theorem wightman (hR : IsWightmanReconstruction μ R) (f : Test 2 n) :
    R.W n (test f) = R.W n f := by
  obtain ⟨_,E,he,hw,_,hu,_⟩ := hR
  exact congrFun (congrFun (hu _ (pair he hw)) n) f

end UniqueCFT.GNS.Spectrum.RailParity
end
