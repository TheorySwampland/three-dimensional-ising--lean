module

public import UniqueCFT.Model.Loop.Increment

/-! The three nonnegative costs of passing from one observed window
to the next. A record can be attached before or after other full
regions. A promotion uses the upper comparison with the record still
present. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Sweep Entropy.Sweep.Curve Entropy.Pulse Entropy.PulseWord.Algebra GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real Set

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {A P B U V : Set ℂ}
    (h : FixedArmLimit hμ hR α t)

include h

theorem upper_region (hp : Region P) (hb : Region B) (hd : Disjoint P B)
    (he : GNS.exactRecorded hμ hR B P) :
    MixedUpper (Pinned.regionProfile (planeLaw ν)) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) P B :=
  h.mixed_upper_exact hp.isOpen hp.bounded hp.curve hb.isOpen hb.bounded hb.curve hd he

theorem lower_region (hp : Region P) (hb : Region B) (hd : Disjoint P B) :
    MixedLower (Pinned.regionProfile (planeLaw ν)) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) P B :=
  h.mixed_lower hp.isOpen hp.bounded hp.curve hb.isOpen hb.bounded hd

theorem extend_lower (hw : RecordedWindows P B U V) (he : GNS.exactRecorded hμ hR B P) :
    GNS.incrementLower hμ hR t P B P (B ∪ U) V := by
  have ht := h.pin_lower hw.windows hw.prior.isOpen hw.prior.bounded hw.prior.curve hw.disjoint
    (h.upper_region hw.prior hw.base hw.prior_base he)
  unfold GNS.incrementLower IncrementLower
  simp only [Function.comp_apply,increment_pin _ (exp_pos _) hw.prior.window hw.base.window
    hw.left.window hw.right.window]
  exact ht

theorem mark_lower (hw : RecordedWindows P B U V) (he : GNS.exactRecorded hμ hR B P) :
    GNS.incrementLower hμ hR t P B (P ∪ U) B V := by
  have hk := hw.prior.union hw.left
  have hd := hw.left_prior.mono_right subset_union_left
  have hp := hw.left_prior.mono_right subset_union_right
  have hh : ComparisonWindows P B (P ∪ U) B V :=
    ⟨hw.prior.window,hw.base.window,hk.window,hw.base.window,hw.right.isOpen,hw.right.bounded,
      disjoint_union_right.mpr ⟨hw.prior_right.symm,hw.base_right.symm⟩,
      disjoint_union_right.mpr ⟨hp.symm,hw.base_right.symm⟩⟩
  exact Curve.mixed_lower (GNS.vacuum_information R) (GNS.completed_local hμ hR)
    (GNS.completed_cover hμ hR 1) (fun _ => exp_pos _) (Pinned.regionProfile_empty _) hh
    (record_mono ν hw.prior.window hw.base.window hw.left.window hw.right.window
      hw.prior_left hw.left_prior)
    (h.upper_region hw.prior hw.base hw.prior_base he) (h.lower_region hk hw.base hd)
    (GNS.mixed_le_mixed hμ hR Subset.rfl subset_union_left)
    (GNS.mixed_apart_probe hμ hR hk hw.base_right hp)

theorem promote_lower (hw : RecordedWindows P B U V)
    (he : GNS.exactRecorded hμ hR B (P ∪ U)) :
    GNS.incrementLower hμ hR t (P ∪ U) B P (B ∪ U) V := by
  have hk := hw.prior.union hw.left
  have hl := hw.base.union hw.left
  have hd := hw.left_prior.mono_right subset_union_left
  have hp := hw.left_prior.mono_right subset_union_right
  have hh : ComparisonWindows (P ∪ U) B P (B ∪ U) V :=
    ⟨hk.window,hw.base.window,hw.prior.window,hl.window,hw.right.isOpen,hw.right.bounded,
      disjoint_union_right.mpr ⟨hp.symm,hw.base_right.symm⟩,
      disjoint_union_right.mpr ⟨hw.prior_right.symm,hw.right_free.symm⟩⟩
  exact Curve.mixed_lower (GNS.vacuum_information R) (GNS.completed_local hμ hR)
    (GNS.completed_cover hμ hR 1) (fun _ => exp_pos _) (Pinned.regionProfile_empty _) hh
    (promote_mono ν hw.prior.window hw.base.window hw.left.window hw.right.window
      hw.prior_left hw.left_prior)
    (h.upper_region hk hw.base hd he) (h.lower_region hw.prior hl
      (hw.disjoint.mono_right subset_union_left))
    (GNS.mixed_promote hμ hR hw.prior hw.base.isOpen hw.left)
    (GNS.mixed_apart_probe hμ hR hw.prior hw.right_free hw.prior_right)

end UniqueCFT.FixedArmLimit
end
