module

public import UniqueCFT.Model.Loop.Detach
public import UniqueCFT.Model.Loop.GateSide

/-! Remove the two groups of measured through-cuts and guards from
the recovered quantum wings. No duality of the thin pieces themselves
is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Sweep Entropy.Sweep.Curve Entropy.Pulse GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Set Real

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {g : Gate}

theorem detach_marks (h : FixedArmLimit hμ hR α t)
    (hg : g.Cuts ∅) (hw : g.Bounded)
    (he : g.GroupDual (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR))
    (hd : g.FarDual (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) true)
    (ht : Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) g.joint (g.restore false) (g.restore true)) :
    GNS.pinTransfer hμ hR t g.marks g.joint (g.near false) (g.near true) := by
  have h₀ := hg.restore_windows hw
  have hl := hg.first_side hw
  have hr := hg.second_side hw
  have h₁ := GNS.pin_congr hμ hR h₀ hl.final (hg.near_mark hw false).symm (.refl _)
    ((GNS.pin_empty hμ hR h₀).mpr ht)
  have h₂ := h.detach hl (GNS.exactRecorded_pure hμ hR he.joint)
    (by rw [empty_union]; exact he.first) (by rw [empty_union]; exact he.first_near) h₁
  rw [empty_union] at h₂
  have h₃ := GNS.pin_swap hμ hR (show RecordedWindows (g.mark false) g.joint (g.near false) (g.restore true) from by simpa only [empty_union] using hl.recorded) h₂
  have h₄ := GNS.pin_congr hμ hR (show RecordedWindows (g.mark false) g.joint
      (g.restore true) (g.near false) from by
        simpa only [empty_union] using hl.recorded.symm) hr.final
    (hg.near_mark hw true).symm (.refl _) h₃
  exact GNS.pin_swap hμ hR hr.recorded (h.detach hr he.first he.both
    (by
      change GNS.exactRecorded hμ hR (g.joint ∪ g.near true) g.marks
      exact hd.inside) h₄)

end UniqueCFT.FixedArmLimit
end
