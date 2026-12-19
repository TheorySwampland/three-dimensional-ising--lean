module

public import StressTensor.IsingIII.Tilt.Branch.Main
public import StressTensor.IsingIII.Tilt.Extension

/-! On a positive-time configuration of distinct points, one compatible
order admits a holomorphic extension to an open convex neighborhood.
The proof uses only finite real boost laws and joint spectral support. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Tilt

open Filter QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport)
open scoped Topology InnerProductSpace

open QFTInfra.Foundation.Tube QFTInfra.WickRotationReconstruction
open OPE.Buffered.Tube (point branchValue chamber Compatible chamber_open chamber_convex
  chamber_wick branchValue_holomorphic reorder_differentiable)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime (ExtendsStress IsContinuation SeparatedKernel)
variable {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : JointField 2 H Λ} {W : JointDistribution 2 Λ} {n : ℕ} {l : Fin n → Λ}
    {v : Circle}
variable {X : Config 2 n}

/-- The selected order and angle may depend on the given configuration. -/
theorem exists_branch (_hJ : J.IsRegular) (hr : J.Represents W) (hs : JointSpectralSupport W)
    (hc : Covariant J) (l : Fin n → Λ) (hX : Function.Injective X) (hp : ∀ i, 0 < X i 0) :
    ∃ π : Equiv.Perm (Fin n), Compatible X π ∧
      ∃ (U : Set (ComplexConfig 2 n)) (F : ComplexConfig 2 n → ℂ),
        IsOpen U ∧ Convex ℝ U ∧ wickRotate X ∈ U ∧ DifferentiableOn ℂ F U ∧
          Set.EqOn F (branchValue W l π) (U ∩ chamber π) := by
  obtain ⟨v, π, hπ, δ, hδ, ht⟩ := inward hX hp
  exact ⟨π, hπ, branch_of_inward hr hs hc l hδ ht⟩

variable {J₀ : JointField 2 H RealTime.Label} {σ : Λ} {τ : JointField.TensorLabel 2 Λ}
    {K : SeparatedKernel Λ}

/-- The shared stress-extension hypothesis supplies the real covariance
law for arbitrary additional field labels. -/
theorem extension_branch (hY : ExtendsStress J₀ J σ τ W) (l : Fin n → Λ)
    (hX : Function.Injective X) (hp : ∀ i, 0 < X i 0) :
    ∃ π : Equiv.Perm (Fin n), Compatible X π ∧
      ∃ (U : Set (ComplexConfig 2 n)) (F : ComplexConfig 2 n → ℂ),
        IsOpen U ∧ Convex ℝ U ∧ wickRotate X ∈ U ∧ DifferentiableOn ℂ F U ∧
          Set.EqOn F (branchValue W l π) (U ∩ chamber π) :=
  exists_branch hY.regular hY.represents hY.spectral (covariant_of_extension hY) l hX hp

set_option pp.proofs true

#check @exists_branch
#print axioms exists_branch
#check @extension_branch
#print axioms extension_branch

end StressTensor.IsingIII.Tilt
end
