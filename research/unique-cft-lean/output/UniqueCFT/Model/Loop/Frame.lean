module

public import UniqueCFT.Model.Loop.Arm
public import UniqueCFT.Entropy.Curve.Frame

/-! A single good radius works in every rigid frame, with no
exceptional translations, directions or lengths. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Sweep Entropy.Pulse Entropy.Sweep.Inner.Saturation GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real Set Metric

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α r u v : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {U V : Set ℂ}
    (h : FixedArmLimit hμ hR α t)

include h

theorem frame_pieces (hα : 0 < α) (hr : 0 < r)
    (he : AtRadius ν t (GNS.unitContact hμ hR) r) (hu : 0 < u) (hv : 0 < v)
    (θ : Circle) (d : ℂ) (ho : IsOpen U) (hp : IsOpen V)
    (hi : U ⊆ Curve.frame θ d ⁻¹' leftArm r (r*u))
    (hj : V ⊆ Curve.frame θ d ⁻¹' rightArm r (r*v))
    (hc : Narrow.CurveCover (frontier U)) (hd : Narrow.CurveCover (frontier V))
    (hx : Curve.Exact (planeNet (completedGround hμ hR).net) (Curve.frame θ d ⁻¹' ball 0 r ∪ U))
    (hy : Curve.Exact (planeNet (completedGround hμ hR).net) (Curve.frame θ d ⁻¹' ball 0 r ∪ V)) :
    Curve.Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (Curve.frame θ d ⁻¹' ball 0 r) U V := by
  have hw := Curve.Windows.arm r (mul_pos hr hu).le (mul_pos hr hv).le
  have ht := (h.arm_transfer hα hr he hu hv).frame (planeEntropy_translation ν)
    (fun _ => exp_pos _) (GNS.vacuum_information R).unit (GNS.completed_rigid hμ hR) hw θ d
  apply h.subcontact (hw.frame θ d) ht ho hp hi hj hc hd _ hx hy
  rw [Curve.frame_disk]
  exact h.exact_inset isOpen_ball isBounded_ball (nonempty_ball.mpr hr) (Curve.Inset.disk hr)

end UniqueCFT.FixedArmLimit
end
