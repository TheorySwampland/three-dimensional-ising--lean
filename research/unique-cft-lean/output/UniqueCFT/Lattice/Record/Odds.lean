module

public import UniqueCFT.Lattice.Record.Probability
public import UniqueCFT.Lattice.ExternalField.PinnedEvent

/-!
# Two background-uniform comparisons for the shell law

One comparison controls both upper shells against both endpoints,
conditional on the entire middle. The second compares the two labels
that parameterize the endpoint vectors. It has only the original pins.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Record

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Mixing Entropy Entropy.Mutual
open scoped Classical

variable {n : ℕ} {k U V M E F : Finset PlaneSite} {Z Y T : Finset ↥(box n)}
    {C : ℝ}

/-- A classical comparison in arbitrary real background fields. -/
def BackgroundBound (S T : Finset ↥(box n)) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ g, CrossRatioBound (blockWeight (boxJ n) g S T) C

/-- The union of the two quantum endpoints in the original cube. -/
def Layout.ends (L : Layout n k U V M) : Finset ↥(box n) :=
  planeBlock L.left_sub ∪ planeBlock L.right_sub

theorem Layout.endpoints_local (L : Layout n k U V M) (u : Pattern U) (v : Pattern V) :
    EventLocal L.ends (endpoints n u v) := by
  rw [endpoints, planeEvent_eq L.left_sub, planeEvent_eq L.right_sub]
  intro σ τ he
  exact and_congr (patternEvent_local _ _ σ τ (fun i hi => he i (Finset.mem_union_left _ hi)))
    (patternEvent_local _ _ σ τ (fun i hi => he i (Finset.mem_union_right _ hi)))

theorem Layout.shell_bound (L : Layout n k U V M) (p : Pattern k)
    (h : BackgroundBound Z L.ends C) (m : Pattern M) (z : Pattern Z)
    (u : Pattern U) (v : Pattern V) :
    shellMass L.pins p m z u v * boxProb L.pins p (planeEvent n m) ≤
      C * recordMass L.pins p (m, z) * planePinnedTable L.pins p u v m := by
  rw [← boxProb_shell, recordMass, ← boxProb_endpoints]
  simp only [boxProb_pinned]
  rw [planeEvent_eq L.middle_sub m]
  exact pinnedProb_inter_pattern_le (boxJ n) 0 Z L.ends (planeBlock L.pins)
    (planeBlockPattern L.pins p) (planeBlock L.middle_sub) (planeBlockPattern L.middle_sub m)
    (patternEvent_local Z z) (L.endpoints_local u v) h.1 h.2

namespace Screen

variable (B : Screen M E Z Y)

def key (i : Pattern M × Pattern Z) := B.label i.1 i.2

theorem key_event (a : Pattern E × Pattern Y) :
    {σ : BoxConfig n | B.key (readPattern M (planeBoxRead σ), readPattern Z σ) = a} =
      event n a := by
  ext σ
  exact (B.observed_iff (m := readPattern M (planeBoxRead σ)) (z := readPattern Z σ)
    (σ := σ) rfl rfl a).symm

theorem label_mass (hk : k ⊆ planeBox n) (p : Pattern k) (a : Pattern E × Pattern Y) :
    labelMass (recordMass hk p) B.key a = boxProb hk p (event n a) := by
  rw [recordMass_label, B.key_event]

theorem joint_label_mass (D : Screen M F Z T) (hk : k ⊆ planeBox n) (p : Pattern k)
    (a : Pattern E × Pattern Y) (b : Pattern F × Pattern T) :
    labelMass (recordMass hk p) (fun i => (B.key i, D.key i)) (a,b) =
      boxProb hk p (event n a ∩ event n b) := by
  rw [recordMass_label, ← B.key_event, ← D.key_event]
  apply congrArg (boxProb hk p)
  ext σ
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Prod.mk.injEq]

theorem label_bound (D : Screen M F Z T) (L : Layout n k U V M) (p : Pattern k)
    (h : BackgroundBound (B.support L) (D.support L.swap) C) :
    LabelBound (recordMass L.pins p) B.key D.key C := by
  intro a b
  rw [B.joint_label_mass, B.label_mass, D.label_mass, ← mul_assoc]
  simp only [boxProb_pinned]
  exact pinnedProb_inter_le (boxJ n) 0 _ _ (planeBlock L.pins) (planeBlockPattern L.pins p)
    (B.event_local L a) (D.event_local L.swap b) h.1 h.2

end Screen
end UniqueCFT.Record
end
