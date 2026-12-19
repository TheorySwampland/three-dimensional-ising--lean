module

public import StressTensor.IsingIII.RadialSpin.Pseudo.Simplicity
public import StressTensor.IsingIII.RadialSpin.Pseudo.Tensor.Main

/-! Vanishing of the even spin-two pseudotensor at radial energy three.
All reflection laws for the pseudotensor are restricted to nonzero normals. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Pseudo

open UniqueCFT.Radial QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)

/-- The two odd mirrors and spin parity at energy three force the third
mirror and the exchange of the odd axes to act with positive sign. -/
theorem fixed_on_probe {x : Space (Probe.law η p)}
    (hx : Wide ((Probe.full h p).isSubsequentialScalingLimit ha) x)
    (hm : Mode (Probe.scale h p) 3 x) :
    let hμ := (Probe.full h p).isSubsequentialScalingLimit ha
    reflect hμ (axis 2) x = x ∧ reflect hμ (axis 1 - axis 0) x = x := by
  have hs := sector ((Probe.full h p).isSubsequentialScalingLimit ha)
    (Probe.conformal h p) h (x := x) ⟨hx, hm⟩
  exact ⟨hs.third, hs.swap⟩

theorem Multiplet.zero_on_probe {W : Tensor →ₗ[ℝ] Space (Probe.law η p)}
    (hW : Multiplet ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p) W) :
    W = 0 :=
  hW.zero_of_third fun _ hx hm => (fixed_on_probe h p ha hx hm).1

/-- The determinant character admits no nonzero even tensor multiplet.
The probe and vanishing sequence are arbitrary and shared by all slots. -/
theorem pseudotensor_zero (W : Tensor →ₗ[ℝ] Space (Probe.law η p))
    (hs : ∀ A, W A.transpose = W A) (ht : W 1 = 0)
    (he : ∀ A, UniqueCFT.Radial.Even ((Probe.full h p).isSubsequentialScalingLimit ha) (W A))
    (hr : ∀ w : Point 2, w ≠ 0 → ∀ A,
      W (transform (householder w) A) =
        -reflect ((Probe.full h p).isSubsequentialScalingLimit ha) w (W A))
    (hm : ∀ A, Mode (Probe.scale h p) 3 (W A)) :
    W = 0 :=
  Multiplet.zero_on_probe h p ha ⟨hs, ht, he, hr, hm⟩

end StressTensor.IsingIII.RadialSpin.Pseudo
