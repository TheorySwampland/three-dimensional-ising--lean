module

public import UniqueCFT.Lattice.PlaneRecordResample
public import UniqueCFT.Lattice.Strip.Window.PatchFactor

/-!
# Conditioning the local update on a visible window record

Sites carrying classical data may be included in the reference ring
even when the local matrix acts only outside the whole window. The
resulting conditional likelihood is the ordinary one for an enlarged
ring, so the same estimates apply to measured and unmeasured trials.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy QFTModel.Ising3D

namespace Patch

variable {U V L : Finset PlaneSite} (s : Patch (U \ V))

theorem ring_label_disjoint (hl : L ⊆ V) : Disjoint s.ring L := by
  have hs := s.outside
  rw [Finset.disjoint_left]
  grind

/-- Same updated sites with the recorded window spins added to the ring. -/
def withLabel (hv : V ⊆ U) (hl : L ⊆ V) : Patch (U \ (V \ L)) where
  sites := s.sites
  ring := s.ring ∪ L
  inside := by
    have hs := s.inside
    intro i hi
    grind
  outside := by
    have hs := s.inside
    have hr := s.outside
    intro i hi
    grind

variable (ν : CriticalState)

def labelProb (hl : L ⊆ V) (d : s.Fixed) (l : Pattern L) (i : Pattern s.sites) :=
  weight (PinnedLaw (planeLaw ν)
    ((split (s.ring_label_disjoint hl) rfl).symm (s.reference d,l))) i

theorem sum_labelProb (d : s.Fixed) (l : Pattern L) (hl : L ⊆ V) :
    ∑ i, s.labelProb ν hl d l i = 1 := sum_weight _ _

theorem labelProb_pos (hl : L ⊆ V) (d : s.Fixed) (l : Pattern L) (i : Pattern s.sites) :
    0 < s.labelProb ν hl d l i := by
  have hd : Disjoint (s.ring ∪ L) s.sites := by
    have hs := s.inside
    have hr := s.outside
    rw [Finset.disjoint_left]
    grind
  let z := (split (s.ring_label_disjoint hl) rfl).symm (s.reference d,l)
  have h := planeLaw_weight_pos ν ((split hd rfl).symm (z,i))
  rw [weight_split] at h
  exact pos_of_mul_pos_right h (weight_nonneg _ _)

theorem labelProb_read (hv : V ⊆ U) (hl : L ⊆ V) (x : PlaneSite → Bool)
    (i : Pattern s.sites) :
    s.labelProb ν hl (readPattern ((U \ V) \ s.sites) x) (readPattern L x) i =
      (s.withLabel hv hl).prob ν (readPattern ((U \ (V \ L)) \ s.sites) x) i := by
  rw [labelProb, reference_read, ← split_readPattern (s.ring_label_disjoint hl) rfl,
    Equiv.symm_apply_apply]
  rfl

theorem inv_ratio_withLabel (hv : V ⊆ U) (hl : L ⊆ V) (x : PlaneSite → Bool) :
    ((s.withLabel hv hl).ratio ν x)⁻¹ =
      s.labelProb ν hl (readPattern ((U \ V) \ s.sites) x) (readPattern L x)
        (readPattern s.sites x) *
      weight (planeLaw ν) (readPattern (U \ s.sites) x) /
        weight (planeLaw ν) (readPattern U x) := by
  rw [s.labelProb_read ν hv hl]
  exact (s.withLabel hv hl).inv_ratio ν x

end Patch

end UniqueCFT.StripWindow
end
