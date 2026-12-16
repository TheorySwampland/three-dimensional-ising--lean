module

public import UniqueCFT.Model.Loop.Common
public import UniqueCFT.Model.Loop.ExactUnion
public import UniqueCFT.Lattice.Curve.Window
public import UniqueCFT.Entropy.Curve.Chain

/-! Inclusion increments of the reconstructed plane. The pure and
recorded versions use the same classical and quantum algebras for
every term of a chain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Pulse Entropy.Sweep Entropy.Sweep.Curve Entropy.PulseWord.Algebra Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Set Real

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a : ℕ → ℝ}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {P B Q C U V : Set ℂ} {t : ℕ → ℝ}

abbrev pinTransfer (t : ℕ → ℝ) :=
  PinTransfers (Pinned.regionProfile (planeLaw ν)) (exp ∘ t) (vacuum R)
    (planeNet (completedGround hμ hR).net) (diagonal hμ hR)

abbrev incrementTransfer (t : ℕ → ℝ) :=
  IncrementTransfers (Pinned.regionProfile (planeLaw ν)) (exp ∘ t) (vacuum R)
    (planeNet (completedGround hμ hR).net) (diagonal hμ hR)

abbrev incrementLower (t : ℕ → ℝ) :=
  IncrementLower (Pinned.regionProfile (planeLaw ν)) (exp ∘ t) (vacuum R)
    (planeNet (completedGround hμ hR).net) (diagonal hμ hR)

abbrev exactRecorded :=
  MixedExact (planeNet (completedGround hμ hR).net) (diagonal hμ hR)

theorem exactRecorded_pure (he : Exact (planeNet (completedGround hμ hR).net) B) :
    exactRecorded hμ hR B ∅ := by
  rw [exactRecorded,MixedExact,union_empty,join_diagonal_empty,join_diagonal_empty]
  exact he

theorem mixed_union (hb : IsOpen B) (hu : IsOpen U) (P : Set ℂ) :
    mixed hμ hR (B ∪ U) P = join (mixed hμ hR B P) (planeNet (completedGround hμ hR).net U) := by
  rw [mixed,mixed,union_plane hμ hR hb hu,join_assoc,
    join_comm _ (diagonal hμ hR P),← join_assoc]

theorem mixed_union_record (hp : Region P) (hu : Region U) (B : Set ℂ) :
    mixed hμ hR B (P ∪ U) = join (mixed hμ hR B P) (diagonal hμ hR U) := by
  rw [mixed,mixed,diagonal_union hμ hR hp.isOpen hu.isOpen hp.curve hu.curve,join_assoc]

theorem mixed_promote (hp : Region P) (hb : IsOpen B) (hu : Region U) :
    mixed hμ hR B (P ∪ U) ≤ mixed hμ hR (B ∪ U) P := by
  rw [mixed_union_record hμ hR hp hu,mixed_union hμ hR hb hu.isOpen]
  exact join_mono le_rfl (diagonal_le hμ hR hu.isOpen hu.curve)

theorem mixed_apart_probe (hp : Region P) (hd : Disjoint B V) (he : Disjoint P V) :
    Apart (mixed hμ hR B P) (planeNet (completedGround hμ hR).net V) :=
  ((completed_local hμ hR).locality hd).join_left
    (((completed_local hμ hR).locality he).mono (diagonal_le hμ hR hp.isOpen hp.curve) le_rfl)

theorem pin_limit (hw : RecordedWindows P B U V) :
    pinTransfer hμ hR t P B U V ↔
      Converges (fun n => pinReading (Pinned.regionProfile (planeLaw ν)) (exp (t n)) P B U V)
        (chargeAt (vacuum R) (mixed hμ hR B P) (mixed hμ hR (B ∪ U) P)
          (planeNet (completedGround hμ hR).net V)) := by
  unfold pinTransfer PinTransfers IncrementTransfers
  have he := fun n => increment_pin (Pinned.regionProfile (planeLaw ν)) (exp_pos (t n))
    hw.prior.window hw.base.window hw.left.window hw.right.window
  simp only [Function.comp_apply,he]
  rfl

theorem pin_empty (hw : RecordedWindows ∅ B U V) :
    pinTransfer hμ hR t ∅ B U V ↔
      Curve.Transfers (planeEntropy ν) (exp ∘ t) (vacuum R)
        (planeNet (completedGround hμ hR).net) B U V := by
  rw [pin_limit hμ hR hw,mixed_union hμ hR hw.base.isOpen hw.left.isOpen,mixed,
    join_diagonal_empty]
  have he := fun n => pinReading_empty (Pinned.regionProfile (planeLaw ν)) (exp_pos (t n))
    hw.base.window hw.left.window hw.right.window
  have hs : Pinned.regionProfile (planeLaw ν) ∅ = planeEntropy ν := by
    funext A
    rw [Pinned.regionProfile_unpinned]
    rfl
  simp only [he,hs]
  rfl

theorem pin_swap (hw : RecordedWindows P B U V) (h : pinTransfer hμ hR t P B U V) :
    pinTransfer hμ hR t P B V U := by
  rw [pin_limit hμ hR hw] at h
  rw [pin_limit hμ hR hw.symm]
  refine h.congr (.of_forall fun n => pinReading_symm _ _ _ _ _ _) ?_
  have hm := completed_local hμ hR
  have v := vacuum_information R
  rw [mixed_union hμ hR hw.base.isOpen hw.left.isOpen,
    mixed_union hμ hR hw.base.isOpen hw.right.isOpen]
  exact FiniteChain.symmetric v.finite v.unit (adjoins _)
    (hm.matrix _ hw.left.isOpen hw.left.bounded) (hm.matrix _ hw.right.isOpen hw.right.bounded)
    (mixed_apart_probe hμ hR hw.prior hw.base_left hw.prior_left).symm (hm.locality hw.gap)
    (mixed_apart_probe hμ hR hw.prior hw.base_right hw.prior_right)

end UniqueCFT.GNS
end
