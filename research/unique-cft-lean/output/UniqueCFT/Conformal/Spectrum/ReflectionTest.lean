module

public import UniqueCFT.Field.GNS.Time
public import QFTModel.Ising3D.QuantumFieldTheory.Definition
import Mathlib.MeasureTheory.Constructions.Pi

/-! The reflection through the standard wedge edge reverses time and
the first spatial coordinate. Its Euclidean counterpart in a reflected
Wick kernel reverses just the first spatial coordinate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum

open MeasureTheory QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped ComplexConjugate

def reflection (x : Point 2) : Point 2 := ![-x 0,-x 1,x 2]

@[simp] theorem reflection_twice (x : Point 2) : reflection (reflection x) = x := by
  ext i
  fin_cases i <;> simp [reflection]

namespace Edge

abbrev Sign := Fin 3 → Bool

def realSign : Sign := ![true,true,false]
def spaceSign : Sign := ![false,true,false]
def timeSign : Sign := ![true,false,false]

def signed (b : Sign) : Point 2 ≃L[ℝ] Point 2 :=
  ContinuousLinearEquiv.piCongrRight fun i =>
    if b i then ContinuousLinearEquiv.neg ℝ (M := ℝ) else ContinuousLinearEquiv.refl ℝ ℝ

theorem signed_apply (b : Sign) (x : Point 2) (i : Fin 3) :
    signed b x i = if b i then -x i else x i := by
  by_cases h : b i <;> simp [signed,h]

theorem signed_twice (b : Sign) (x : Point 2) : signed b (signed b x) = x := by
  ext i
  rw [signed_apply, signed_apply]
  split <;> simp

theorem signed_real (x : Point 2) : signed realSign x = reflection x := by
  ext i
  fin_cases i <;> simp [signed_apply,realSign,reflection]

theorem signed_time (x : Point 2) :
    signed timeSign x = QFTInfra.OsterwalderSchraderAxiom.timeReflection 2 x := by
  ext i
  fin_cases i <;> simp [signed_apply,timeSign,QFTInfra.OsterwalderSchraderAxiom.timeReflection]

theorem signed_volume (b : Sign) : MeasurePreserving (signed b) volume volume := by
  let f (i : Fin 3) := if b i then (-· : ℝ → ℝ) else id
  have hf (i : Fin 3) : MeasurePreserving (f i) volume volume := by
    unfold f
    split
    · exact Measure.measurePreserving_neg _
    · exact MeasurePreserving.id _
  have he : (signed b : Point 2 → Point 2) = fun x i => f i (x i) := by
    funext x i
    rw [signed_apply]
    unfold f
    split <;> rfl
  rw [he]
  exact volume_preserving_pi hf

def joint (b : Sign) (n : ℕ) : Config 2 n ≃L[ℝ] Config 2 n :=
  ContinuousLinearEquiv.piCongrRight fun _ => signed b

variable {n : ℕ}

theorem joint_apply (b : Sign) (x : Config 2 n) (i : Fin n) :
    joint b n x i = signed b (x i) := rfl

theorem joint_twice (b : Sign) (x : Config 2 n) : joint b n (joint b n x) = x :=
  funext fun i => signed_twice b (x i)

theorem joint_volume (b : Sign) (n : ℕ) :
    MeasurePreserving (joint b n) volume volume :=
  volume_preserving_pi fun _ => signed_volume b

def conjugateTest (b : Sign) (f : Test 2 n) : Test 2 n :=
  SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (joint b n) f)

theorem conjugateTest_apply (b : Sign) (f : Test 2 n) (x : Config 2 n) :
    conjugateTest b f x = conj (f (joint b n x)) := rfl

theorem conjugateTest_flat (b : Sign) {f : Test 2 n} (hf : VanishesOnDiagonal f) :
    VanishesOnDiagonal (conjugateTest b f) := by
  intro k x hx
  have hx' : joint b n x ∈ coincidenceLocus 2 n := by
    obtain ⟨i,j,hij,he⟩ := hx
    exact ⟨i,j,hij,congrArg (signed b) he⟩
  change iteratedFDeriv ℝ k (Complex.conjCLE ∘
    ((f : Config 2 n → ℂ) ∘ (joint b n).toContinuousLinearMap)) x = 0
  rw [Complex.conjCLE.iteratedFDeriv_comp_left]
  erw [(joint b n).toContinuousLinearMap.iteratedFDeriv_comp_right
    (x := x) (i := k) (f.smooth k) le_rfl]
  rw [show (joint b n).toContinuousLinearMap x = joint b n x from rfl, hf k _ hx']
  ext
  simp

def flat (b : Sign) (f : ZeroTest 2 n) : ZeroTest 2 n :=
  ⟨conjugateTest b f.val,conjugateTest_flat b f.property⟩

end Edge

def reflectionTest (f : RealTest) : RealTest :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (Edge.signed Edge.realSign) f

theorem reflectionTest_apply (f : RealTest) (x : Point 2) :
    reflectionTest f x = f (reflection x) :=
  congrArg f (Edge.signed_real x)

@[simp] theorem reflectionTest_twice (f : RealTest) :
    reflectionTest (reflectionTest f) = f := by
  apply SchwartzMap.ext
  intro x
  rw [reflectionTest_apply, reflectionTest_apply, reflection_twice]

end UniqueCFT.GNS.Spectrum
end
