module

public import StressTensor.IsingIII.Tilt.Word.Main
public import StressTensor.IsingIII.OPE.Buffered.Tube.Boundary

/-! Real Lorentz covariance in the absolute forward tube. The compact
product identity is proved on the original domain. Uniqueness of the
holomorphic boundary value transfers the finite sum to points. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Tilt

open Filter QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport)
open scoped Topology InnerProductSpace

open QFTInfra.Foundation.Tube QFTInfra.WickRotationReconstruction
open Matrix
open RealTime.Candidate (liftMatrix act properMatrix lorentz_boundary boundary_eq)
open OPE.Buffered.Tube (point joint_boundary)

variable {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : JointField 2 H Λ} {W : JointDistribution 2 Λ} {n : ℕ} {l : Fin n → Λ}
    {v : Circle}

theorem tube_covariant (hr : J.Represents W) (hs : JointSpectralSupport W)
    {U : H ≃ₗᵢ[ℂ] H} (hp : J.Preserves U) {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsProperOrthochronous A)
    {m : Fin n → ℕ} {k : ∀ i, Fin (m i) → Λ} {d : ∀ i, Fin (m i) → ℂ}
    (hc : ∀ i, Transforms J U A (l i) (k i) (d i))
    {Z : ComplexConfig 2 n} (hz : Z ∈ forwardTube 2 n) :
    point (W n l) Z =
      ∑ a : ∀ i, Fin (m i), (∏ i, d i (a i)) *
        point (W n (fun i => k i (a i))) (act (liftMatrix A) Z) := by
  let g := properMatrix A hA
  have hb := UniqueCFT.Tube.boundary_sum fun a : ∀ i, Fin (m i) =>
    (lorentz_boundary (joint_boundary hs n (fun i => k i (a i))) g).const_mul
      (∏ i, d i (a i))
  refine boundary_eq (joint_boundary hs n l) hb ?_ Z hz
  intro u hu
  exact word_covariant hr hp hA hc u (lorentzCompSchwartz g u) hu
    (fun x => lorentzCompSchwartz_apply g u x)

end StressTensor.IsingIII.Tilt
end
