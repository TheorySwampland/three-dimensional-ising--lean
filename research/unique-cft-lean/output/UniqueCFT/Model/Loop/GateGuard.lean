module

public import UniqueCFT.Model.Loop.GateSide
public import UniqueCFT.Model.Loop.Detach

/-! Returning the guards to the unmeasured exterior. Each classical
comparison is made with the opposite full wing and the joint base,
which are both separated from the guard being returned. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Sweep.Curve Entropy.Pulse GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Set Real Narrow

variable {g : Gate} {P : Set ℂ}

namespace Entropy.Sweep.Curve.Gate.Cuts

variable (h : g.Cuts P) (w : g.Bounded)

include h

theorem guards_wings (i : Bool) : Disjoint g.guards (g.wing i) :=
  disjoint_union_left.mpr ⟨h.guards_wing false i,h.guards_wing true i⟩

theorem guards_joint : Disjoint g.guards g.joint :=
  disjoint_union_left.mpr ⟨h.guard_joint false,h.guard_joint true⟩

theorem clean_guard (i : Bool) : Disjoint (g.guard i) (g.priorGuard i) := by
  cases i
  · exact disjoint_empty _
  · exact h.guards.symm

include w

theorem guard_addition (i : Bool) :
    Addition (g.priorGuard i) g.joint (g.wing i) (g.wing (!i)) (g.guard i) := by
  have hi : g.priorGuard i ⊆ g.guards := by
    cases i
    · exact empty_subset _
    · exact subset_union_left
  have h₁ := (h.guards_joint).mono_left hi
  have h₂ (j) := (h.guards_wings j).mono_left hi
  exact ⟨⟨w.priorGuard i,w.joint,w.wing i,w.wing (!i),
      disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨h₁,h₂ i⟩,h₂ (!i)⟩,
      (h.central i).symm,(h.central (!i)).symm,h.across i⟩,w.guard i,
    disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨disjoint_union_right.mpr
      ⟨h.clean_guard i,h.guard_joint i⟩,h.guards_wing i i⟩,h.guards_wing i (!i)⟩⟩

end Entropy.Sweep.Curve.Gate.Cuts

namespace FixedArmLimit

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} (h : FixedArmLimit hμ hR α t)

include h

theorem remove_guard_side (hg : g.Cuts ∅) (hs : CurveCover g.seam) (hw : g.Bounded) (i : Bool)
    (he : g.GuardDual (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) i)
    (ht : GNS.pinTransfer hμ hR t (g.priorGuard i ∪ g.guard i) g.joint
      (g.wing i) (g.wing (!i))) :
    GNS.pinTransfer hμ hR t (g.priorGuard i) g.joint (g.wing i) (g.wing (!i)) := by
  have hd := ((hg.guard_free i).closure hs (hw.guard i).isOpen
    ((hw.wing (!i)).isOpen.union hw.joint.isOpen)).symm
  rw [union_comm] at hd
  exact h.remove_guard (hg.guard_addition hw i) hd he.base he.wing he.opposite ht

theorem restore_guards (hg : g.Cuts ∅) (hs : CurveCover g.seam) (hw : g.Bounded)
    (he : ∀ i, g.GuardDual (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) i)
    (ht : GNS.pinTransfer hμ hR t g.guards g.joint (g.wing false) (g.wing true)) :
    Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R) (planeNet (completedGround hμ hR).net)
      g.joint (g.wing false) (g.wing true) := by
  have h₁ := h.remove_guard_side hg hs hw true (he true)
    (GNS.pin_swap hμ hR (hg.guard_addition hw true).recorded.symm ht)
  have h₂ := GNS.pin_swap hμ hR (hg.guard_addition hw true).current h₁
  have h₃ := h.remove_guard_side hg hs hw false (he false) (by
    rw [show g.priorGuard false = ∅ from rfl,empty_union]
    exact h₂)
  exact (GNS.pin_empty hμ hR (hg.guard_addition hw false).current).mp h₃

end FixedArmLimit
end UniqueCFT
end
