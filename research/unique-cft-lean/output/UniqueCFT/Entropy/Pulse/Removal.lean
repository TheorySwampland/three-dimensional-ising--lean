module

public import UniqueCFT.Entropy.Pulse.Cap
public import UniqueCFT.Entropy.Pulse.Placement
public import UniqueCFT.Entropy.WordMatrixUnit

/-!
# Removing the two exterior arms

First test the right arm against the terminal disk and the segment
with its left arm still attached. Then test the left arm against the
initial disk and the segment. The two finiteness hypotheses are exactly
the two summands of the exterior loss, in reverse order.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {D E A L R U : VonNeumannAlgebra H}

theorem ClosedOver.arms (h : ClosedOver A L) (k : ClosedOver (join A L) R)
    (ha : Apart A (join L R)) : ClosedOver A (join L R) := by
  let B := meet (join A (join L R)) (join L R).commutant
  have hg : B ≤ join A (join L R) ∧ B ≤ (join L R).commutant := le_meet.mp le_rfl
  have he : B ≤ join A L := by
    have hn : B ≤ meet (join (join A L) R) R.commutant :=
      le_meet.mpr ⟨hg.1.trans_eq (join_assoc _ _ _).symm, hg.2.trans (anti (le_join_right _ _))⟩
    exact hn.trans_eq k
  exact le_antisymm
    ((le_meet.mpr ⟨he, hg.2.trans (anti (le_join_left _ _))⟩).trans_eq h)
    (le_meet.mpr ⟨le_join_left _ _,ha⟩)

/-- An empty arm may be handled as a matrix factor. For a nonempty
arm it suffices to rejoin the rest of the original disk exterior. -/
def Removable (Ω : H) (D L : VonNeumannAlgebra H) : Prop :=
  Factor L ∨ Cyclic D Ω ∧ Cyclic L Ω ∧
    ∃ T, Apart T L ∧ join T L = D.commutant

theorem Removable.closed (h : Removable Ω D L) (v : Vacuum Ω)
    (hr : (spatialGain Ω).Represents Ω) (hd : D ≤ A) (ha : Apart A L)
    (ht : (spatialGain Ω).test L) (hf : chargeAt Ω D A L ≠ ⊤) : ClosedOver A L := by
  rcases h with h | ⟨hdΩ,hlΩ,T,hT,he⟩
  · exact h.closedOver ha
  apply v.chain.transport v.dual hr hd ha hdΩ hlΩ ht
    (closedOver_of_rejoin (ha.mono hd le_rfl) hT he)
  exact ne_top_of_le_ne_top hf (v.dual hd ha ht)

theorem closedOver_of_external (v : Vacuum Ω) (hr : (spatialGain Ω).Represents Ω)
    (hl : Removable Ω D L) (hu : Removable Ω E R)
    (hd : D ≤ A) (he : E ≤ A) (ha : Apart A (join L R)) (hb : Apart L R)
    (ht : (spatialGain Ω).test L) (ht' : (spatialGain Ω).test R)
    (hf : external Ω L D E R A ≠ ⊤) : ClosedOver A (join L R) := by
  obtain ⟨h₁,h₂⟩ := ENNReal.add_ne_top.mp hf
  have hx := ha.mono le_rfl (le_join_left _ _)
  have hy := (ha.mono le_rfl (le_join_right _ _)).join_left hb
  exact (hl.closed v hr hd hx ht h₁).arms
    (hu.closed v hr (he.trans (le_join_left _ _)) hy ht' h₂) ha

theorem piece_of_external (v : Vacuum Ω) (hr : (spatialGain Ω).Represents Ω)
    (hl : Removable Ω D L) (hu : Removable Ω E R)
    (hd : D ≤ A) (he : E ≤ A) (ha : Apart A (join L R)) (hb : Apart L R)
    (ht : (spatialGain Ω).test L) (ht' : (spatialGain Ω).test R)
    (hf : external Ω L D E R A ≠ ⊤) (hc : cap A (join L R) = U) :
    A = cap U (join L R) := by
  rw [← hc]
  exact (closedOver_of_external v hr hl hu hd he ha hb ht ht' hf).cap_cap_eq.symm

end UniqueCFT.Entropy.PulseWord.Algebra
end
