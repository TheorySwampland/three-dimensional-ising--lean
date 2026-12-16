module

public import UniqueCFT.Entropy.Loop.Anchor.Average
public import UniqueCFT.Entropy.Curve.Reading
public import UniqueCFT.Entropy.SweepAnnulus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith

/-! Splitting the original two-sided pressure price using a finite
cutoff. One exterior wing is retained in full. The second wing is
truncated, costing at most the exterior information of a fixed window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Anchor Set Geometry MeasureTheory
open scoped Pointwise

variable {S : Finset Site → ℝ} {A B D V W X T : Set ℂ} {N : ℝ}

private theorem local_reading (S : Finset Site → ℝ) (hN : 0 < N)
    (hb : Window B) (ha : Window A) (hv : Window V) :
    Curve.reading S N B A V =
      conditional (average S) (magnify N B) (magnify N A) (magnify N V) := by
  have h₀ := hb.magnify hN
  have h₁ := ha.magnify hN
  have h₂ := hv.magnify hN
  rw [Curve.reading,conditional,planeReading_eq (h₀.union h₁),planeReading_eq (h₀.union h₂),
    planeReading_eq h₀,planeReading_eq ((h₀.union h₁).union h₂)]
  rfl

private theorem exterior_nonneg (he : ExteriorMonotone S) (h₀ : S ∅ = 0)
    (hx : Window X) (ht : Window T) (hi : X ⊆ T) : 0 ≤ exteriorCost S X T := by
  have h := mutualCost_le_exteriorCost he window_empty window_empty hx ht
    (empty_subset X) hi (by simp)
  simpa only [mutualCost,empty_union,average_empty h₀,add_zero,sub_zero] using h

theorem truncated (he : ExteriorMonotone S) (h₀ : S ∅ = 0) (hN : 0 < N)
    (ha : Window A) (hb : Window B) (hd : Window D) (hv : Window V)
    (hw : Window W) (ht : Window T) (hi : B ∪ V ⊆ T)
    (hu : T \ (B ∪ V) = D ∪ A ∪ W) (hk : T \ (B ∪ A ∪ V) = D ∪ W) :
    exchange S (magnify N A) (magnify N B) (magnify N D) ≤
      Curve.reading S N B A V + Curve.reading S N D A W +
      exteriorCost S (magnify N (B ∪ A ∪ V)) (magnify N T) := by
  have hc := exterior_nonneg he h₀ ((hb.union hv).magnify hN) (ht.magnify hN) (image_mono hi)
  have hm (Y : Set ℂ) : magnify N T \ magnify N Y = magnify N (T \ Y) := by
    exact (image_sdiff (show Function.Injective (fun z : ℂ => N • z) from
      smul_right_injective ℂ hN.ne') T Y).symm
  rw [exteriorCost,hm,hu] at hc
  rw [local_reading S hN hb ha hv,local_reading S hN hd ha hw,exteriorCost,hm,hk,
    conditional,conditional,exchange,union_comm (magnify N A) (magnify N B),
    union_comm (magnify N A) (magnify N D)]
  simp only [magnify,image_union] at hc ⊢
  linarith only [hc]

private theorem avoid {Y : Set ℂ} (hN : 0 < N) (hy : Window Y) (hz : volume Y = 0) :
    ∀ᵐ ω ∂law, sites ω (magnify N Y) = ∅ := by
  have h : volume (magnify N Y) = 0 := by
    change volume (N • Y) = 0
    rw [Measure.addHaar_smul_of_nonneg volume hN.le,hz,mul_zero]
  have hi := integrable_sites (fun t => (t.card : ℝ)) (hy.magnify hN)
  have ht := integral_card_sites (hy.magnify hN)
  rw [measureReal_def,h,ENNReal.toReal_zero] at ht
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => Nat.cast_nonneg _) hi).mp ht] with ω hω
  simpa using hω

theorem redistribute (hs : Submodular S) (hN : 0 < N)
    {J P Q Y : Set ℂ} (ha : Window A) (hb : Window B) (hv : Window V)
    (hj : Window J) (hp : Window P) (hq : Window Q) (hy : Window Y) (hz : volume Y = 0)
    (h₁ : A ⊆ P ∪ Y) (h₂ : V ⊆ Q ∪ Y) (h₃ : J ⊆ B)
    (h₄ : B ⊆ P ∪ Q ∪ J ∪ Y) (h₅ : Disjoint P Q) :
    Curve.reading S N B A V ≤ Curve.reading S N J P Q := by
  obtain ⟨hi,h⟩ := Curve.sample_eq S hN hb ha hv
  obtain ⟨hi',h'⟩ := Curve.sample_eq S hN hj hp hq
  rw [← h,← h']
  apply integral_mono_ae hi hi'
  filter_upwards [avoid hN hy hz] with ω hω
  have mono {U Z : Set ℂ} (hw : Window Z) (hu : U ⊆ Z ∪ Y) :
      sites ω (magnify N U) ⊆ sites ω (magnify N Z) := by
    have hl : sites ω (magnify N U) ⊆ sites ω (magnify N (Z ∪ Y)) :=
      sites_mono ((hw.union hy).magnify hN).bounded (image_mono hu) ω
    rw [show magnify N (Z ∪ Y) = magnify N Z ∪ magnify N Y from image_union _ _ _,
      sites_union (hw.magnify hN).bounded (hy.magnify hN).bounded,hω,Finset.union_empty] at hl
    exact hl
  apply Inner.Polygon.Rectangle.move_condition hs (mono hp h₁) (mono hq h₂)
    (sites_mono (hb.magnify hN).bounded (image_mono h₃) ω) _
    (sites_disjoint (hp.magnify hN) (hq.magnify hN) (Curve.scaled_disjoint hN h₅) ω)
  change sites ω (magnify N B) ⊆ sites ω (magnify N P) ∪ sites ω (magnify N Q) ∪ sites ω (magnify N J)
  rw [← sites_union (hp.magnify hN).bounded (hq.magnify hN).bounded,
    ← sites_union ((hp.magnify hN).union (hq.magnify hN)).bounded (hj.magnify hN).bounded]
  simp only [magnify,← image_union]
  exact mono ((hp.union hq).union hj) h₄

end UniqueCFT.Entropy.Sweep.Splice
end
