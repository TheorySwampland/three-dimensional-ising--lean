module

public import UniqueCFT.Model.Loop.MeasuredLimit
public import UniqueCFT.Model.Loop.RecordShrink
public import UniqueCFT.Entropy.Curve.CommonUpper
public import UniqueCFT.Conformal.Curve.CopyChain

/-! Four unconditioned readings at a fixed separation. Only the
left quantum region is tested. The smaller right side is a classical
record, while the larger right side may include quantum spins. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Sweep Entropy.Pulse Entropy.PulseWord.Algebra GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Narrow Real Set Filter

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {A L B W V : Set ℂ}
    (h : FixedArmLimit hμ hR α t)

include h

theorem four_upper
    (oa : IsOpen A) (ba : Bornology.IsBounded A) (ol : IsOpen L) (bl : Bornology.IsBounded L)
    (ob : IsOpen B) (bb : Bornology.IsBounded B) (ow : IsOpen W) (bw : Bornology.IsBounded W)
    (ov : IsOpen V) (hv : V ⊆ W) (ca : CurveCover (frontier A)) (cl : CurveCover (frontier L))
    (cb : CurveCover (frontier B)) (cw : CurveCover (frontier W)) (cv : CurveCover (frontier V))
    (h₁ : Disjoint A L) (h₂ : Disjoint B W)
    (hd : Disjoint (closure (A ∪ L)) (closure (B ∪ W)))
    (ea : Curve.MixedExact (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) A L)
    (eb : Curve.MixedExact (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) B W)
    {r : ℕ → ℝ}
    (hr : ∀ n, r n =
      Curve.measuredMean (planeLaw ν) (exp (t n)) A L B W -
      Curve.measuredMean (planeLaw ν) (exp (t n)) A L ∅ V -
      Curve.measuredMean (planeLaw ν) (exp (t n)) ∅ L B W +
      Curve.measuredMean (planeLaw ν) (exp (t n)) ∅ L ∅ V) :
    Curve.UpperReading r (chargeAt (GNS.vacuum R)
      (join (GNS.diagonal hμ hR L) (GNS.diagonal hμ hR V))
      (join (GNS.diagonal hμ hR L) (GNS.mixed hμ hR B W))
      (planeNet (completedGround hμ hR).net A)) := by
  have hm := GNS.completed_local hμ hR
  have bv := bw.subset hv
  have ce : CurveCover (frontier (∅ : Set ℂ)) := by rw [frontier_empty]; exact CurveCover.empty
  have el := GNS.mixedExact_empty hμ hR ol cl
  have ev := GNS.mixedExact_empty hμ hR ov cv
  have hil : closure (∅ ∪ L) ⊆ closure (A ∪ L) := by
    rw [empty_union]; exact closure_mono subset_union_right
  have hiv : closure (∅ ∪ V) ⊆ closure (B ∪ W) := by
    rw [empty_union]; exact closure_mono (hv.trans subset_union_right)
  have t₁ := h.measured_limit oa ba ol bl ob bb ow bw cl cw h₁ h₂ hd ca cb ea eb
  have t₂ := h.measured_limit oa ba ol bl isOpen_empty Bornology.isBounded_empty ov bv
    cl cv h₁ (empty_disjoint _) (hd.mono_right hiv) ca ce ea ev
  have t₃ := h.measured_limit isOpen_empty Bornology.isBounded_empty ol bl ob bb ow bw
    cl cw (empty_disjoint _) h₂ (hd.mono_left hil) ce cb el eb
  have t₄ := h.measured_limit isOpen_empty Bornology.isBounded_empty ol bl isOpen_empty
    Bornology.isBounded_empty ov bv cl cv (empty_disjoint _) (empty_disjoint _) (hd.mono hil hiv)
    ce ce el ev
  simp only [GNS.mixed_empty] at t₂ t₃ t₄
  have hf := (h.measured_lower oa ba ol bl ob bb ow bw cl cw h₁ h₂ hd).1
  have he : Apart (GNS.diagonal hμ hR L) (GNS.diagonal hμ hR L) :=
    Planar.represent_apart _ (Planar.diagonal_apart μ L L)
  have ha := (hm.locality h₁).mono le_rfl (GNS.diagonal_le hμ hR ol cl)
  have hi : GNS.diagonal hμ hR V ≤ GNS.mixed hμ hR B W :=
    (Planar.represent_mono _ (Planar.diagonal_mono μ hv)).trans (le_join_right _ _)
  have hlo (X Y : Set ℂ) (oy : IsOpen Y) (cy : CurveCover (frontier Y)) :
      GNS.mixed hμ hR X Y ≤ planeNet (completedGround hμ hR).net (X ∪ Y) :=
    PulseWord.Algebra.join_le.mpr ⟨hm.isotone subset_union_left,
      (GNS.diagonal_le hμ hR oy cy).trans (hm.isotone subset_union_right)⟩
  have ha' := (hm.locality (hd.mono subset_closure subset_closure)).mono
    (hlo A L ol cl) (hlo B W ow cw)
  exact Curve.record_four_upper (GNS.vacuum_information R) (matrixChains _)
    he (hm.matrix _ oa ba) ha hi ha' hf t₁ t₂ t₃ t₄ hr

end UniqueCFT.FixedArmLimit
end
