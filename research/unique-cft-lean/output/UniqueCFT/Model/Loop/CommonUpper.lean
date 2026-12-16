module

public import UniqueCFT.Model.Loop.CommonFour

/-! Both choices of the right endpoint at a fixed positive separation.
All four signed terms use unconditioned mixed information. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Sweep Entropy.Pulse Entropy.PulseWord.Algebra GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Narrow Real Set

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {A L Y W P : Set ℂ}
    (h : FixedArmLimit hμ hR α t)

include h

theorem classical_upper (hw : Curve.Windows P A Y) (ca : CurveCover (frontier A))
    (cy : CurveCover (frontier Y)) (ol : IsOpen L) (ow : IsOpen W)
    (cl : CurveCover (frontier L)) (cw : CurveCover (frontier W)) (il : L ⊆ P) (iw : W ⊆ P)
    (hd : Disjoint (closure (A ∪ L)) (closure (Y ∪ W)))
    (ea : Curve.MixedExact (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) A L)
    : Curve.UpperReading
      (fun n => Curve.readReading (Pinned.regionProfile (planeLaw ν)) (exp (t n)) (L ∪ W) A Y)
      (chargeAt (GNS.vacuum R) (GNS.diagonal hμ hR (L ∪ W))
        (join (GNS.diagonal hμ hR (L ∪ W)) (GNS.diagonal hμ hR Y))
        (planeNet (completedGround hμ hR).net A)) := by
  have bl := hw.base_bound.subset il
  have bw := hw.base_bound.subset iw
  have wl : Window L := ⟨ol.measurableSet,bl⟩
  have ww : Window W := ⟨ow.measurableSet,bw⟩
  have hal := hw.base_left.symm.mono_right il
  have co : CurveCover (frontier (W ∪ Y)) := (cw.union cy).mono
    ((frontier_union_subset _ _).trans (union_subset_union inter_subset_left inter_subset_right))
  have hd' : Disjoint (closure (A ∪ L)) (closure (∅ ∪ (W ∪ Y))) := by
    rwa [empty_union,union_comm W Y]
  have hu := h.four_upper hw.left hw.left_bound ol bl isOpen_empty Bornology.isBounded_empty
    (ow.union hw.right) (bw.union hw.right_bound) ow subset_union_left ca cl
    (by rw [frontier_empty]; exact CurveCover.empty) co cw hal (empty_disjoint _) hd' ea
    (GNS.mixedExact_empty hμ hR (ow.union hw.right) co)
    (r := fun n => Curve.readReading (Pinned.regionProfile (planeLaw ν)) (exp (t n)) (L ∪ W) A Y)
    (fun n => Curve.readReading_measured _ (exp_pos (t n)) hw.left_window wl hw.right_window ww)
  rw [GNS.mixed_empty,GNS.diagonal_union hμ hR ow hw.right cw cy,← join_assoc,
    ← GNS.diagonal_union hμ hR ol ow cl cw] at hu
  exact hu

theorem common_upper (hw : Curve.Windows P A Y) (ca : CurveCover (frontier A))
    (cy : CurveCover (frontier Y)) (ol : IsOpen L) (ow : IsOpen W)
    (cl : CurveCover (frontier L)) (cw : CurveCover (frontier W)) (il : L ⊆ P) (iw : W ⊆ P)
    (hd : Disjoint (closure (A ∪ L)) (closure (Y ∪ W)))
    (ea : Curve.MixedExact (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) A L)
    (ey : Curve.MixedExact (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) Y W) :
    Curve.CommonUpper (Pinned.regionProfile (planeLaw ν)) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) (L ∪ W) A Y := by
  have bl := hw.base_bound.subset il
  have bw := hw.base_bound.subset iw
  have wl : Window L := ⟨ol.measurableSet,bl⟩
  have ww : Window W := ⟨ow.measurableSet,bw⟩
  have hal := hw.base_left.symm.mono_right il
  constructor
  · have hu := h.four_upper hw.left hw.left_bound ol bl hw.right hw.right_bound ow bw ow
      Subset.rfl ca cl cy cw cw hal (hw.base_right.symm.mono_right iw) hd ea ey
      (r := fun n => Curve.pinReading (Pinned.regionProfile (planeLaw ν)) (exp (t n)) (L ∪ W) ∅ A Y)
      (fun n => Curve.pinReading_measured _ (exp_pos (t n)) hw.left_window wl hw.right_window ww)
    rw [GNS.mixed,join_comm (planeNet _ Y),← join_assoc,← GNS.diagonal_union hμ hR ol ow cl cw] at hu
    exact hu
  exact h.classical_upper hw ca cy ol ow cl cw il iw hd ea

end UniqueCFT.FixedArmLimit
end
