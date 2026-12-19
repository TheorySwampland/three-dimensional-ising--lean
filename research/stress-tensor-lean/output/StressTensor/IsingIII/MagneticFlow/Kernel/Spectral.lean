module

public import StressTensor.IsingIII.MagneticFlow.Kernel.Tube
public import StressTensor.IsingIII.OPE.Buffered.Tube.Boundary

/-! # Conservation of the canonical joint spectral representative -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.MagneticFlow.Kernel

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTInfra.Foundation.Tube (forwardTube)
open QFTInfra.Foundation.Minkowski (metric)
open OPE.Buffered.Tube (joint_boundary point)
open RealTime.Candidate (Word)
open UniqueCFT.Tube (Boundary cbasis)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Λ : Type*} {Y : JointField 2 H Λ} {W : JointDistribution 2 Λ}
    {τ : JointField.TensorLabel 2 Λ} {n : ℕ}

/-- All three identities hold for the canonical spectral representative
before passing to a Euclidean continuation. -/
theorem spectral (hW : Y.Represents W) (hs : JointSpectralSupport W)
    (ht : Y.ConservedTensor τ) (l : Fin n → Λ)
    {z : ComplexConfig 2 (n+1)} (hz : z ∈ forwardTube 2 (n+1)) :
    let F : Word (n+1) := fun i j => point (W (n+1) (Fin.cons (τ i j) l))
    (∀ i j, F i j z = F j i z) ∧
    (∑ i, metric ℂ 2 i i * F i i z = 0) ∧
    (∀ j, ∑ i, metric ℂ 2 i i * fderiv ℂ (F i j) z (cbasis 0 i) = 0) := by
  let F : Word (n+1) := fun i j => point (W (n+1) (Fin.cons (τ i j) l))
  have hB (i j) : Boundary (F i j) (marked W τ l i j) :=
    joint_boundary hs (n+1) (Fin.cons (τ i j) l)
  exact ⟨tube_symmetric hW ht l hB hz, tube_trace hW ht l hB hz, tube_divergence hW ht l hB hz⟩

end StressTensor.IsingIII.MagneticFlow.Kernel
