module

public import UniqueCFT.Model.Loop.RecordLower
public import UniqueCFT.Model.Loop.MixedUpper
public import UniqueCFT.Model.Loop.MixedJoin

/-! A free quantum probe against a second classical reading. The
smaller record has exact mixed duality even when its full quantum
part is empty, so no regularity of a joint quantum boundary is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Sweep Entropy.Pulse Entropy.PulseWord.Algebra GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Set Real Narrow

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {P Q A Y : Set ℂ}
    (h : FixedArmLimit hμ hR α t)

include h

theorem upper_record (ho : IsOpen P) (hb : Bornology.IsBounded P)
    (hc : CurveCover (frontier P)) :
    Curve.MixedUpper (Pinned.regionProfile (planeLaw ν)) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) P ∅ :=
  h.mixed_upper_exact ho hb hc isOpen_empty Bornology.isBounded_empty
    (by rw [frontier_empty]; exact CurveCover.empty) (disjoint_empty _)
    (GNS.mixedExact_empty hμ hR ho hc)

theorem read_subset_lower (hoP : IsOpen P) (hbP : Bornology.IsBounded P)
    (hp : CurveCover (frontier P)) (hoQ : IsOpen Q) (hbQ : Bornology.IsBounded Q)
    (hq : CurveCover (frontier Q)) (hoA : IsOpen A) (hbA : Bornology.IsBounded A)
    (hi : Q ⊆ P) (hd : Disjoint P A) :
    Curve.LowerCost (fun n => Curve.readReading (Pinned.regionProfile (planeLaw ν))
      (exp (t n)) Q A P) (chargeAt (GNS.vacuum R) (GNS.diagonal hμ hR Q)
        (GNS.diagonal hμ hR P) (planeNet (completedGround hμ hR).net A)) := by
  have hP : Window P := ⟨hoP.measurableSet,hbP⟩
  have hQ : Window Q := ⟨hoQ.measurableSet,hbQ⟩
  have hA : Window A := ⟨hoA.measurableSet,hbA⟩
  have hu : Q ∪ (P \ Q) = P := by
    ext z
    simp only [mem_union,mem_sdiff]
    exact ⟨fun h => h.elim (fun hx => hi hx) And.left, fun hp => or_iff_not_imp_left.mpr fun hq => ⟨hp,hq⟩⟩
  have hm := GNS.completed_local hμ hR
  have hW : Curve.ComparisonWindows Q ∅ P ∅ A :=
    ⟨hQ,window_empty,hP,window_empty,hoA,hbA,
      by rw [union_empty]; exact hd.symm.mono_right hi,by rw [union_empty]; exact hd.symm⟩
  have h₁ := h.upper_record hoQ hbQ hq
  have h₂ := h.mixed_lower hoP hbP hp isOpen_empty Bornology.isBounded_empty (disjoint_empty _)
  have h₃ := Curve.record_mono ν hQ window_empty (hP.sdiff hQ) hA
    disjoint_sdiff_self_right (by rw [hu,empty_union]; exact hd)
  rw [hu] at h₃
  have ha := (hm.locality (empty_disjoint A)).join_left
    ((hm.locality hd).mono (GNS.diagonal_le hμ hR hoP hp) le_rfl)
  have ht := Curve.mixed_lower (GNS.vacuum_information R) hm (GNS.completed_cover hμ hR 1)
    (fun _ => exp_pos _) (Pinned.regionProfile_empty _) hW h₃ h₁ h₂
    (GNS.mixed_le_mixed hμ hR Subset.rfl hi) ha
  let S := Pinned.regionProfile (planeLaw ν)
  have hz (n : ℕ) (W : Set ℂ) : Curve.pinEntropy S (exp (t n)) W ∅ = 0 := by
    simp only [Curve.pinEntropy,Curve.pinValue,Curve.sites_scaled_empty,S,
      Pinned.regionProfile_empty,MeasureTheory.integral_zero]
  have he (n : ℕ) : Curve.increment S (exp (t n)) Q ∅ P ∅ A =
      Curve.readReading S (exp (t n)) Q A P := by
    rw [Curve.increment,Curve.conditionalEntropy,Curve.conditionalEntropy,
      Curve.readReading_eq S (exp_pos _) hQ hA hP,union_eq_self_of_subset_left hi,
      empty_union,hz,hz,sub_zero,sub_zero]
  change Curve.LowerCost (fun n => Curve.increment S (exp (t n)) Q ∅ P ∅ A)
    (chargeAt (GNS.vacuum R) (GNS.mixed hμ hR ∅ Q) (GNS.mixed hμ hR ∅ P)
      (planeNet (completedGround hμ hR).net A)) at ht
  simp only [he,GNS.mixed_empty] at ht
  exact ht

theorem classical_lower (hw : Curve.Windows P A Y) (hp : CurveCover (frontier P))
    (hy : CurveCover (frontier Y)) :
    Curve.LowerCost (fun n => Curve.readReading (Pinned.regionProfile (planeLaw ν))
      (exp (t n)) P A Y) (chargeAt (GNS.vacuum R) (GNS.diagonal hμ hR P)
        (join (GNS.diagonal hμ hR P) (GNS.diagonal hμ hR Y))
        (planeNet (completedGround hμ hR).net A)) := by
  have hc : CurveCover (frontier (P ∪ Y)) := (hp.union hy).mono
    ((frontier_union_subset _ _).trans (union_subset_union inter_subset_left inter_subset_right))
  have ht := h.read_subset_lower (hw.base.union hw.right) (hw.base_bound.union hw.right_bound) hc
    hw.base hw.base_bound hp hw.left hw.left_bound subset_union_left
    (disjoint_union_left.mpr ⟨hw.base_left,hw.gap.symm⟩)
  have he (n : ℕ) : Curve.readReading (Pinned.regionProfile (planeLaw ν)) (exp (t n)) P A (P ∪ Y) =
      Curve.readReading (Pinned.regionProfile (planeLaw ν)) (exp (t n)) P A Y := by
    rw [Curve.readReading_eq _ (exp_pos _) hw.base_window hw.left_window
      (hw.base_window.union hw.right_window),Curve.readReading_eq _ (exp_pos _) hw.base_window
      hw.left_window hw.right_window,← union_assoc,union_self]
  simp only [he,GNS.diagonal_union hμ hR hw.base hw.right hp hy] at ht
  exact ht

end UniqueCFT.FixedArmLimit
end
