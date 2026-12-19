module

public import StressTensor.IsingIII.MagneticFlow.Kernel.Wick
public import StressTensor.IsingIII.MagneticFlow.Kernel.Analytic

/-! # Tensor identities at every separated Euclidean insertion -/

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

variable (hW : Y.Represents W) (hK : IsContinuation W K) (ht : Y.ConservedTensor τ)
    (l : Fin n → Λ) (x : Config 2 n) (hx : Function.Injective x)
    {u : Point 2} (hu : u ∉ Set.range x)

include hW hK ht hx hu

theorem symmetric (i j : Fin 3) :
    stressComponent K τ l x u i j = stressComponent K τ l x u j i := by
  apply sub_eq_zero.mp
  refine continue_zero (fun X => entry K τ l i j X - entry K τ l j i X)
    (fun _ h => (entry_analytic hK τ l i j h).sub (entry_analytic hK τ l j i h))
    ?_ (Fin.cons u x) (Fin.cons_injective_iff.mpr ⟨hu, hx⟩)
  obtain ⟨F, hB, he⟩ := chamber hK τ l
  intro X hX
  rw [he i j X hX, he j i X hX, mul_comm (b i),
    tube_symmetric hW ht l hB (IsingI.wickRotate_mem_forwardTube hX) i j, sub_self]

theorem traceless :
    ∑ i, stressComponent K τ l x u i i = 0 := by
  refine continue_zero (fun X => ∑ i, entry K τ l i i X)
    (fun _ h => Finset.analyticAt_fun_sum _ fun i _ => entry_analytic hK τ l i i h)
    ?_ (Fin.cons u x) (Fin.cons_injective_iff.mpr ⟨hu, hx⟩)
  obtain ⟨F, hB, he⟩ := chamber hK τ l
  intro X hX
  simp only [fun i => he i i X hX, b_mul]
  exact tube_trace hW ht l hB (IsingI.wickRotate_mem_forwardTube hX)

/-- The divergence vanishes at every separated insertion, including a
point at the same Euclidean time as one or more of the other labels. -/
theorem divergence (j : Fin 3) :
    ∑ i, fderiv ℝ (fun v => stressComponent K τ l x v i j) u (Pi.single i 1) = 0 := by
  have hx' : Function.Injective (Fin.cons u x) := Fin.cons_injective_iff.mpr ⟨hu, hx⟩
  trans ∑ i, fderiv ℝ (entry K τ l i j) (Fin.cons u x) (basis 0 i)
  · exact Finset.sum_congr rfl fun i _ => partial_cons (entry_analytic hK τ l i j hx') i
  refine continue_zero (fun X => ∑ i, fderiv ℝ (entry K τ l i j) X (basis 0 i))
    (fun _ h => Finset.analyticAt_fun_sum _ fun i _ =>
      analytic_partial (entry_analytic hK τ l i j h) (basis 0 i)) ?_ (Fin.cons u x) hx'
  obtain ⟨F, hB, he⟩ := chamber hK τ l
  intro X hX
  simp only [fun i => entry_derivative i j (hB i j) (he i j) hX, ← Finset.mul_sum]
  rw [tube_divergence hW ht l hB (IsingI.wickRotate_mem_forwardTube hX) j, mul_zero]

end StressTensor.IsingIII.MagneticFlow.Kernel
