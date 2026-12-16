module

public import UniqueCFT.Model.Loop.MixedLower
public import UniqueCFT.Model.Loop.MixedRecord
public import UniqueCFT.Lattice.Curve.Monotone
public import UniqueCFT.Entropy.Curve.MixedLower

/-! Mixed increments with a classical prior. Only the smaller
condition needs an upper estimate. The larger condition is treated
by interior tests on the actual magnetic plane. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Pulse Entropy.PulseWord.Algebra GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Set Real

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {P B U V L A S : Set ℂ}

namespace FixedArmLimit

variable (h : FixedArmLimit hμ hR α t)
include h

theorem pin_lower (hw : Curve.Windows B U V) (hp : IsOpen P) (hp' : Bornology.IsBounded P)
    (hc : Narrow.CurveCover (frontier P)) (hd : Disjoint P (B ∪ U ∪ V))
    (hu : Curve.MixedUpper (Pinned.regionProfile (planeLaw ν)) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) P B) :
    Curve.LowerCost (fun n => Curve.pinReading (Pinned.regionProfile (planeLaw ν))
      (exp (t n)) P B U V) (chargeAt (GNS.vacuum R) (GNS.mixed hμ hR B P)
        (GNS.mixed hμ hR (B ∪ U) P) (planeNet (completedGround hμ hR).net V)) := by
  have hm := GNS.completed_local hμ hR
  have hP : Window P := ⟨hp.measurableSet,hp'⟩
  obtain ⟨h₁,h₂⟩ := disjoint_union_right.mp hd
  have hl := h.mixed_lower hp hp' hc (hw.base.union hw.left) (hw.base_bound.union hw.left_bound) h₁
  have hV : Disjoint (B ∪ U) V := disjoint_union_left.mpr ⟨hw.base_right,hw.gap⟩
  have hW : Curve.ComparisonWindows P B P (B ∪ U) V :=
    ⟨hP,hw.base_window,hP,hw.base_window.union hw.left_window,hw.right,hw.right_bound,
      disjoint_union_right.mpr ⟨h₂.symm,hw.base_right.symm⟩,
      disjoint_union_right.mpr ⟨h₂.symm,hV.symm⟩⟩
  have hA := (hm.locality hV).join_left ((hm.locality h₂).mono
    (GNS.diagonal_le hμ hR hp hc) le_rfl)
  have ht := Curve.mixed_lower (GNS.vacuum_information R) hm (GNS.completed_cover hμ hR 1)
    (fun _ => exp_pos _) (Pinned.regionProfile_empty _) hW
    (Curve.extend_mono ν hP hw.base_window hw.left_window hw.right_window hw.gap)
    hu hl (join_mono (hm.isotone subset_union_left) le_rfl) hA
  unfold Curve.IncrementLower at ht
  simp only [Curve.increment_pin _ (exp_pos _) hP hw.base_window
    hw.left_window hw.right_window] at ht
  exact ht

theorem record_lower (hw : Curve.Windows L S A) (hc : Narrow.CurveCover (frontier L))
    (hu : Curve.MixedUpper (Pinned.regionProfile (planeLaw ν)) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) L ∅) :
    Curve.LowerCost (fun n => Curve.pinReading (Pinned.regionProfile (planeLaw ν))
      (exp (t n)) L ∅ S A) (chargeAt (GNS.vacuum R) (GNS.diagonal hμ hR L)
        (GNS.mixed hμ hR A L) (planeNet (completedGround hμ hR).net S)) := by
  have hW : Curve.Windows ∅ A S :=
    ⟨isOpen_empty,hw.right,hw.left,Bornology.isBounded_empty,hw.right_bound,hw.left_bound,
      empty_disjoint _,empty_disjoint _,hw.gap.symm⟩
  have ht := h.pin_lower hW hw.base hw.base_bound hc
    (by rw [empty_union]; exact disjoint_union_right.mpr ⟨hw.base_right,hw.base_left⟩) hu
  simp only [empty_union,GNS.mixed_empty] at ht
  simp_rw [Curve.pinReading_symm _ _ L ∅ S A]
  exact ht

end FixedArmLimit
end UniqueCFT
end
