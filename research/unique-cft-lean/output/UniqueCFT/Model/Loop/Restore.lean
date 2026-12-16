module

public import UniqueCFT.Model.Loop.GateExtract
public import UniqueCFT.Model.Loop.RestoreCut
public import UniqueCFT.Model.Loop.Opening

/-! Recovering an entire physical cut from its separated contacts.
All lattice comparisons use the original scale and the same sampled
plane. Every loss is returned before moving the pieces of the original
conditioning region back into place. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Sweep.Curve Entropy.Pulse GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Set Real Narrow

variable {g : Gate} {B U V : Set ℂ}

theorem Entropy.Sweep.Curve.Gate.Conditions.change_seam
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M D : Set ℂ → VonNeumannAlgebra H} (h : g.Conditions M D B U V) (S : Set ℂ) :
    Gate.Conditions M D {g with seam := S} B U V :=
  ⟨⟨h.groups.group,h.groups.earlier,h.groups.joint,h.groups.first,h.groups.first_near,
      h.groups.both⟩,
    fun i => ⟨(h.far i).outside,(h.far i).inside,(h.far i).full⟩,
    fun i => ⟨(h.cut i).base,(h.cut i).opposite,(h.cut i).before,(h.cut i).after,
      (h.cut i).before_both,(h.cut i).after_both⟩,
    fun i => ⟨(h.guard i).base,(h.guard i).wing,(h.guard i).opposite⟩,
    ⟨h.opening.wing,h.opening.left,h.opening.right,h.opening.hole,h.opening.opened,
      h.opening.full⟩⟩

namespace FixedArmLimit

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} (h : FixedArmLimit hμ hR α t)

include h

theorem restore_gate (hg : g.Cuts ∅) (hh : g.Opens ∅ B U V) (hs : CurveCover g.seam)
    (hr : g.Regions) (ho : g.OpenSets)
    (he : g.Conditions (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) B U V)
    (hw : GeneralWindows B U V)
    (hc : ∀ k < g.count, Windows (g.base k) (g.piece false k) (g.piece true k))
    (ht : ∀ k < g.count, Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (g.base k) (g.piece false k) (g.piece true k)) :
    Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) B U V := by
  have hb : g.Bounded := ⟨hr,ho,he.opening.wing⟩
  have h₁ := h.group_transfer hg hs hc ht (fun k hk _ => he.groups.group k hk) he.groups.earlier
  have h₂ := h.extract_marks hg hs hb he.groups (he.far true) (hg.collected_windows hs hc le_rfl) h₁
  have h₃ := h.restore_far hg hs hb he.far h₂
  have h₄ := h.restore_cuts hg hs hb he.cut h₃
  have h₅ := h.restore_guards hg hs hb he.guard h₄
  have hopp := (he.guard false).opposite
  change GNS.exactRecorded hμ hR (g.joint ∪ g.wing true) ∅ at hopp
  rw [GNS.exactRecorded,MixedExact,union_empty,GNS.join_diagonal_empty,GNS.join_diagonal_empty] at hopp
  exact h.restore_opening hg hh hs hr ho he.opening he.groups.joint hopp hw h₅

theorem restore_inner (hg : g.Cuts ∅) (hh : g.Opens ∅ B U V) (hs : CurveCover g.seam)
    (hr : g.Regions)
    (he : g.Admitted (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) B U V)
    (hb : CurveCover (frontier B)) (hu : CurveCover (frontier U)) (hv : CurveCover (frontier V))
    (hw : GeneralWindows (interior B) (interior U) (interior V))
    (hc : ∀ k < g.count, Windows (interior (g.base k)) (interior (g.piece false k))
      (interior (g.piece true k)))
    (ht : ∀ k < g.count, Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (interior (g.base k)) (interior (g.piece false k))
        (interior (g.piece true k))) :
    Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (interior B) (interior U) (interior V) := by
  have ho : (g.opened B U V).OpenSets :=
    ⟨fun _ _ => isOpen_interior,fun _ _ _ => isOpen_interior,isOpen_interior,
      fun _ => isOpen_interior,fun _ => isOpen_interior,fun _ => isOpen_interior,
      fun _ => isOpen_interior⟩
  exact h.restore_gate (hg.opened B U V) hh.opened (hr.opened_seam hs hb hu hv)
    (hr.opened B U V) ho (Gate.Conditions.change_seam he _) hw hc ht

end FixedArmLimit
end UniqueCFT
end
