module

public import UniqueCFT.Model.Loop.BentDisk
public import UniqueCFT.Model.Loop.ForwardCorners
import Mathlib.Tactic.Linarith

/-! Application of a transverse unit-disk transfer to the straight
and rolling probes with the original positive and negative shifts. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Geometry.Roll Geometry.Collar.Band Entropy Entropy.Sweep Entropy.Pulse
open GNS.Spectrum Narrow Set Metric Real
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {d κ ψ x b k : ℝ}

/-- The two windows can be arbitrary rectifiable wings on the
indicated sides of the disk. -/
def GNS.UnitAcross (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) (t : ℕ → ℝ) : Prop :=
  ∀ ⦃s u ρ : ℝ⦄ ⦃A B : Set ℂ⦄, Sector s u → 0 < ρ → AcrossDisk 1 s u ρ A B →
    Curve.Windows (ball 0 1) A B → CurveCover (frontier A) → CurveCover (frontier B) →
    Curve.ExactUnions (planeNet (completedGround hμ hR).net) (ball 0 1) A B →
    Curve.Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (ball 0 1) A B

namespace FixedArmLimit

private theorem small_probe {s : ℝ} (hs : 0 < s) :
    ∃ ρ ∈ Ioc (0:ℝ) (1/2000000), 40*ρ ≤ s := by
  let r := min (1/2000000 : ℝ) (s/40)
  have hr : 0 < r := lt_min (by norm_num) (by linarith)
  exact ⟨r,⟨hr,min_le_left _ _⟩,by linarith only [show r ≤ s/40 from min_le_right _ _]⟩

variable (h : FixedArmLimit hμ hR α t) (hα : 0 < α) (ht : GNS.UnitAcross hμ hR t)
include h hα ht

theorem straight_disk (hd : d ∈ Icc (3/2) 3) (hp : ψ ∈ Ioc 0 (2*π/3))
    (hκ : κ ∈ Ioc 0 1) (hx : x ∈ Ioc 0 (κ/2048)) (hb : b ∈ Icc 0 (x/2)) :
    Curve.Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (ball 0 1) (linear κ b) (g x '' rear d ψ) := by
  obtain ⟨ρ,hρ,hs⟩ := small_probe hκ.1
  have hx' : |x| ≤ 1/32 := by rw [abs_of_pos hx.1]; linarith only [hx.2,hκ.2]
  exact h.bent_transfer (linear_twin hd hp.2 hκ hx hb.2 hρ hs)
    (by linarith only [hκ.1]) (open_linear _ _) (image_rear_open hd hx' ψ)
    (linear_curve ⟨hκ.1.le,hκ.2⟩ ⟨hb.1,by linarith only [hb.2,hx.2,hκ.2]⟩)
    (rear_image_curve hd hp.1.le hx') (h.straight_corners hα hd hp hκ hx hb)
    (fun {_ _ _ _} hS hρ hA => ht hS hρ hA)

theorem rolling_disk (hd : d ∈ Icc (3/2) 3) (hp : ψ ∈ Ioc 0 (2*π/3))
    (hx : x ∈ Ioc 0 (1/32)) (hk : 0 ≤ k) (hb : 0 ≤ b) (he : k+b ≤ x/2) :
    Curve.Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (ball 0 1) (front d k b) (g (-x) '' rear d ψ) := by
  obtain ⟨ρ,hρ,hs⟩ := small_probe hx.1
  have hx' : |-x| ≤ 1/32 := by rw [abs_neg,abs_of_pos hx.1]; exact hx.2
  exact h.bent_transfer (front_twin hd hp.2 hx hk he hρ hs)
    (by linarith only [hx.1]) (open_front _ _ _) (image_rear_open hd hx' ψ)
    (front_curve (by linarith only [hd.1]) ⟨hk,by linarith only [he,hb,hx.2]⟩ hb)
    (rear_image_curve hd hp.1.le hx') (h.roll_corners hα hd hp hx hk hb he)
    (fun {_ _ _ _} hS hρ hA => ht hS hρ hA)

end FixedArmLimit
end UniqueCFT
end
