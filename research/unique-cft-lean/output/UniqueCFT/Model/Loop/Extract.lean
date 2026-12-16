module

public import UniqueCFT.Model.Loop.Cost
public import UniqueCFT.Lattice.Curve.Addition

/-! Extract a near piece after reading a record, directly from the
complete quantum arm. Promoting the record and adding the unused part
of the arm form a single increment. Its lower bound requires duality
only before promotion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Sweep.Curve Entropy.Pulse Entropy.PulseWord.Algebra GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real Set

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {P B U V T E : Set ℂ}

theorem Entropy.Sweep.Curve.Addition.drop_mono (ν : CriticalState)
    (hw : Addition P B U V T) (he : RecordedWindows P B E V) (hu : U ⊆ E) (ht : T ⊆ E) :
    ProbeMonotone (Pinned.regionProfile (planeLaw ν)) (P ∪ T) (B ∪ U) P (B ∪ E) V := by
  have hp := promote_mono ν hw.after.prior.window hw.after.base.window hw.after.left.window
    hw.after.right.window hw.after.prior_left hw.after.left_prior
  have hx := extend_mono ν hw.after.prior.window (hw.after.base.union hw.extra).window
    he.left.window he.right.window he.gap
  have hi : B ∪ U ∪ T ∪ E = B ∪ E := by
    rw [union_assoc B U T,union_assoc B (U ∪ T) E,union_eq_right.mpr (union_subset hu ht)]
  rw [hi] at hx
  intro s hs X hX hXV
  rw [increment_chain _ s (P ∪ T) (B ∪ U) P (B ∪ U ∪ T) P (B ∪ E) X,
    increment_chain _ s (P ∪ T) (B ∪ U) P (B ∪ U ∪ T) P (B ∪ E) V]
  exact add_le_add (hp hs hX hXV) (hx hs hX hXV)

theorem GNS.drop_inclusion (hw : Addition P B U V T) (hu : U ⊆ E) (ht : T ⊆ E) :
    mixed hμ hR (B ∪ U) (P ∪ T) ≤ mixed hμ hR (B ∪ E) P := by
  have hi : B ∪ U ∪ T ⊆ B ∪ E :=
    union_subset (union_subset_union Subset.rfl hu) (ht.trans subset_union_right)
  apply le_trans _ (mixed_le_mixed hμ hR hi (Subset.rfl : P ⊆ P))
  rw [mixed_union_record hμ hR hw.current.prior hw.extra,
    mixed_union hμ hR hw.after.base.isOpen hw.extra.isOpen]
  exact join_mono le_rfl (diagonal_le hμ hR hw.extra.isOpen hw.extra.curve)

namespace FixedArmLimit

variable (h : FixedArmLimit hμ hR α t)
include h

theorem drop_lower (hw : Addition P B U V T) (he : RecordedWindows P B E V)
    (hu : U ⊆ E) (ht : T ⊆ E)
    (hbut : GNS.exactRecorded hμ hR (B ∪ U) (P ∪ T)) :
    GNS.incrementLower hμ hR t (P ∪ T) (B ∪ U) P (B ∪ E) V := by
  have hw' := hw.after
  have hp := hw'.prior.union hw'.left
  have hh : ComparisonWindows (P ∪ T) (B ∪ U) P (B ∪ E) V :=
    ⟨hp.window,hw'.base.window,he.prior.window,(he.base.union he.left).window,
      he.right.isOpen,he.right.bounded,disjoint_union_right.mpr
        ⟨(hw'.left_prior.mono_right subset_union_right).symm,hw'.base_right.symm⟩,
      disjoint_union_right.mpr ⟨he.prior_right.symm,he.right_free.symm⟩⟩
  exact Curve.mixed_lower (GNS.vacuum_information R) (GNS.completed_local hμ hR)
    (GNS.completed_cover hμ hR 1) (fun _ => exp_pos _) (Pinned.regionProfile_empty _) hh
    (hw.drop_mono ν he hu ht)
    (h.upper_region hp hw'.base (hw'.left_prior.mono_right subset_union_left) hbut)
    (h.lower_region he.prior (he.base.union he.left) (he.disjoint.mono_right subset_union_left))
    (GNS.drop_inclusion hw hu ht)
    (GNS.mixed_apart_probe hμ hR he.prior he.right_free he.prior_right)

theorem extract_near (hw : Addition P B U V T) (he : RecordedWindows P B E V)
    (hu : U ⊆ E) (ht : T ⊆ E) (hb : GNS.exactRecorded hμ hR B P)
    (hbt : GNS.exactRecorded hμ hR B (P ∪ T))
    (hbut : GNS.exactRecorded hμ hR (B ∪ U) (P ∪ T))
    (hfull : GNS.pinTransfer hμ hR t P B E V) :
    GNS.pinTransfer hμ hR t (P ∪ T) B U V := by
  have hl := GNS.completed_local hμ hR
  exact Curve.IncrementTransfers.middle hfull (h.mark_lower hw.mark hb)
    (h.extend_lower hw.recorded hbt) (h.drop_lower hw he hu ht hbut) (GNS.vacuum_information R)
    (hl.matrix _ hw.current.right.isOpen hw.current.right.bounded)
    (GNS.mixed_le_mixed hμ hR Subset.rfl subset_union_left)
    (GNS.mixed_le_mixed hμ hR subset_union_left Subset.rfl)
    (GNS.drop_inclusion hw hu ht)
    (GNS.mixed_apart_probe hμ hR he.prior he.right_free he.prior_right)

end FixedArmLimit
end UniqueCFT
end
