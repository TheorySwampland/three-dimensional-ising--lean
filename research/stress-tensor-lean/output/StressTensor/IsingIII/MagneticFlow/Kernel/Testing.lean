module

public import StressTensor.IsingIII.RealTime.Candidate.Joint
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Definition.Extension

/-! # Testing the first stress slot with an arbitrary joint word -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.MagneticFlow.Kernel

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open QFTInfra.WightmanAxiom (JointField JointDistribution)
open QFTInfra.Foundation.Tube (forwardTube)
open QFTInfra.Foundation.Minkowski (metric)
open QFTInfra.WickRotationReconstruction (wickRotate)
open QFTInfra.OsterwalderSchraderAxiom (orderedPositiveTimeRegion)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (IsContinuation SeparatedKernel stressComponent wickFactor orderedTube)
open RealTime.Candidate (CompactProduct partialTest b b_mul)
open UniqueCFT.Tube (Boundary basis cbasis testDeriv tubePartial)
open scoped SchwartzMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Λ : Type*} {Y : JointField 2 H Λ} {W : JointDistribution 2 Λ}
    {τ : JointField.TensorLabel 2 Λ} {K : SeparatedKernel Λ} {n : ℕ}

open RealTime.Candidate (Window Distribution)

/-- A compact product, written with the distinguished stress test first. -/
def First (g : Window) (f : Fin n → Window) (u : Test 2 (n+1)) : Prop :=
  ∀ x, u x = g (x 0) * ∏ k : Fin n, f k (x k.succ)

theorem split_first {u : Test 2 (n+1)} (hu : CompactProduct u) :
    ∃ (g : Window) (f : Fin n → Window), First g f u := by
  obtain ⟨φ,_,he⟩ := hu
  refine ⟨JointField.complexify (φ 0), fun k => JointField.complexify (φ k.succ), ?_⟩
  intro x
  rw [he, Fin.prod_univ_succ]
  rfl

variable {g : Window} {f : Fin n → Window} {u : Test 2 (n+1)}

/-- Differentiating the joint product in slot zero leaves the whole
spectator product fixed. -/
theorem First.derivative (hu : First g f u) (i : Fin 3) :
    First (partialTest i g) f (testDeriv 0 i u) := by
  intro x
  let γ := fun t : ℝ => x + t • basis 0 i
  let y := fun t : ℝ => x 0 + t • Radial.axis i
  have hγ : HasDerivAt γ (basis 0 i) 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const (basis 0 i)).const_add x
  have hy : HasDerivAt y (Radial.axis i) 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const (Radial.axis i)).const_add (x 0)
  have hd := (u.hasFDerivAt (γ 0)).comp_hasDerivAt 0 hγ
  rw [show γ 0 = x by simp [γ]] at hd
  apply hd.unique
  let c := ∏ k : Fin n, f k (x k.succ)
  have he : (u : Config 2 (n+1) → ℂ) ∘ γ = fun t => g (y t) * c := by
    funext t
    rw [Function.comp_apply, hu]
    simp [γ, y, basis, c, Radial.axis]
  rw [he]
  have hg := (g.hasFDerivAt (y 0)).comp_hasDerivAt 0 hy
  simpa only [Function.comp_def, y, zero_smul, add_zero] using! hg.mul_const c

/-- The arbitrary list to the right of the stress is a vector on the
invariant joint domain. -/
def input (Y : JointField 2 H Λ) (l : Fin n → Λ) (f : Fin n → Window) : Y.domain :=
  Y.word (List.ofFn fun k => (l k, f k)) Y.vacuum

def marked (W : JointDistribution 2 Λ) (τ : JointField.TensorLabel 2 Λ) (l : Fin n → Λ) :
    Distribution (n+1) := fun i j => W _ (Fin.cons (τ i j) l)

theorem First.moment (hu : First g f u) (hw : Y.Represents W)
    (τ : JointField.TensorLabel 2 Λ) (l : Fin n → Λ) (i j : Fin 3) :
    marked W τ l i j u = ⟪Y.vacuum.val, (Y.act (τ i j) g (input Y l f)).val⟫_ℂ := by
  let t : Fin (n+1) → Window := Fin.cons g f
  have he (x : Config 2 (n+1)) : u x = ∏ k, t k (x k) := by
    rw [hu, Fin.prod_univ_succ]
    simp only [t, Fin.cons_zero, Fin.cons_succ]
  rw [marked, hw _ _ t _ he, JointField.wordVector, List.ofFn_succ, JointField.vector,
    JointField.word, List.map_cons, List.prod_cons]
  simp only [t, Fin.cons_zero, Fin.cons_succ]
  rfl

end StressTensor.IsingIII.MagneticFlow.Kernel
