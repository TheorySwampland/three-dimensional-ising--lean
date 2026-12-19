module

public import StressTensor.IsingIII.MagneticFlow.Kernel.Testing

/-! # Tensor identities on the forward tube with arbitrary remaining labels -/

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

open RealTime.Candidate (Word boundary_eq boundary_zero metric_sum)
open UniqueCFT.Tube (boundary_sum)

theorem metric_pair (y : H) {D : Submodule ℂ H} (A : Fin 3 → D)
    (he : (A 0).val = ∑ k : Fin 2, (A k.succ).val) :
    ∑ i, metric ℂ 2 i i * ⟪y, (A i).val⟫_ℂ = 0 := by
  have hd := congrArg (fun w : D => ⟪y, w.val⟫_ℂ) (metric_sum A he)
  simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, inner_sum,
    inner_smul_right, inner_zero_right] using hd

variable (hW : Y.Represents W) (ht : Y.ConservedTensor τ) (l : Fin n → Λ)
    {F : Word (n+1)} (hB : ∀ i j, Boundary (F i j) (marked W τ l i j))
    {z : ComplexConfig 2 (n+1)} (hz : z ∈ forwardTube 2 (n+1))

include hW ht hB hz

theorem tube_symmetric (i j : Fin 3) : F i j z = F j i z := by
  refine boundary_eq (hB i j) (hB j i) ?_ z hz
  intro u hu
  obtain ⟨g, f, hx⟩ := split_first hu
  rw [hx.moment hW τ l i j, hx.moment hW τ l j i, ht.symmetric i j]

theorem tube_trace :
    ∑ i, metric ℂ 2 i i * F i i z = 0 := by
  refine boundary_zero (boundary_sum fun i : Fin 3 => (hB i i).const_mul (metric ℂ 2 i i))
    ?_ z hz
  intro u hu
  obtain ⟨g, f, hx⟩ := split_first hu
  simp only [hx.moment hW τ l]
  exact metric_pair Y.vacuum.val (fun i => Y.act (τ i i) g (input Y l f))
    (ht.traceless g (input Y l f))

/-- Integration by parts moves the derivative onto the first test.
No tensor condition is imposed on any of the other labels. -/
theorem tube_divergence (j : Fin 3) :
    ∑ i, metric ℂ 2 i i * fderiv ℂ (F i j) z (cbasis 0 i) = 0 := by
  refine boundary_zero (boundary_sum fun i : Fin 3 =>
    ((hB i j).differentiate 0 i).const_mul (metric ℂ 2 i i)) ?_ z hz
  intro u hu
  obtain ⟨g, f, hx⟩ := split_first hu
  simp only [mul_neg, Finset.sum_neg_distrib, neg_eq_zero,
    fun i => (hx.derivative i).moment hW τ l i j]
  exact metric_pair Y.vacuum.val (fun i => Y.act (τ i j) (partialTest i g) (input Y l f))
    (ht.conserved j g (input Y l f))

end StressTensor.IsingIII.MagneticFlow.Kernel
