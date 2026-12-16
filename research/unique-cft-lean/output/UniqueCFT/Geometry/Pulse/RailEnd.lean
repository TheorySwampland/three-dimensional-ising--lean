module

public import UniqueCFT.Geometry.Pulse.RailFrame
public import UniqueCFT.Geometry.Pulse.Separate
import Mathlib.Tactic.Linarith

/-! Beyond the two endpoints of a balanced path the horizontal rails
are flat. For a point past the final disk center the semicircle directly
above it bounds both null coordinates. Elsewhere the nearest endpoint
already supplies the strict spacelike inequality. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set

variable {R L x : ℝ} {p : Point} {b c : ℝ → ℝ}

theorem rawArm_final (hp : p ∈ rawArm R L true b c) (hb : b L = 0) (hc : c L = 0)
    (u : ℝ) (hu : u ∈ Icc (-R) R) : spacelike p (u,width R u + L,u) := by
  have he := hp.2.2 (u,1) (Or.inl ⟨hu,rfl⟩)
  simpa [cap, hb, hc] using he

theorem rawArm_overhang (hp : p ∈ rawArm R L true b c) (hb : b L = 0) (hc : c L = 0)
    (hx : L < p.2.1) : |p.1| < R := by
  have hu := abs_lt.mp hp.1.1
  have hw : p.2.1 - L < width R p.2.2 := sub_lt_iff_lt_add.mpr (by simpa [hb] using hp.2.1)
  have hx' := sub_pos.mpr hx
  have he {u : ℝ} (h : u ∈ Icc (-R) R) (h' : width R u = p.2.1 - L) :
      0 < (p.1 - u) * (p.2.2 - u) := by
    simpa [spacelike,h'] using rawArm_final hp hb hc u h
  apply abs_lt.mpr
  constructor
  · obtain ⟨v,hv,hv'⟩ := intermediate_value_Ioo hu.1.le (continuous_width R).continuousOn
      (show p.2.1-L ∈ Ioo (width R (-R)) (width R p.2.2) from ⟨by simpa, hw⟩)
    have h := he ⟨hv.1.le, hv.2.le.trans hu.2.le⟩ hv'
    exact hv.1.trans (sub_pos.mp (pos_of_mul_pos_left h (sub_nonneg.mpr hv.2.le)))
  · obtain ⟨v,hv,hv'⟩ := intermediate_value_Ioo' hu.2.le (continuous_width R).continuousOn
      (show p.2.1-L ∈ Ioo (width R R) (width R p.2.2) from ⟨by simpa, hw⟩)
    have h := he ⟨hu.1.le.trans hv.1.le, hv.2.le⟩ hv'
    rw [← neg_mul_neg, neg_sub, neg_sub] at h
    exact (sub_pos.mp (pos_of_mul_pos_left h (sub_nonneg.mpr hv.1.le))).trans hv.2

theorem spacelike_flat_ends (hp : p ∈ rawArm R L true b c) (hb : b L = 0) (hc : c L = 0)
    (hx : x ∉ Ioo 0 L) (u : ℝ) (hu : u = R ∨ u = -R) : spacelike p (u,x,u) := by
  have hv := abs_lt.mp hp.1.1
  have hR : 0 < R := (abs_nonneg _).trans_lt hp.1.1
  have hu' : u ∈ Icc (-R) R := by rcases hu with rfl | rfl <;> constructor <;> linarith
  have hw : width R u = 0 := by rcases hu with rfl | rfl <;> simp
  rcases le_or_gt x 0 with h | h
  · have hm := hp.1.2.2 u hu'
    have hn : 0 < p.2.1 := (Real.sqrt_nonneg _).trans_lt hp.1.2.1
    simp only [rim,hw,orient_true,spacelike,sub_zero] at hm ⊢
    exact hm.trans_le (add_le_add le_rfl (pow_le_pow_left₀ hn.le (by linarith only [h]) _))
  have hL := le_of_not_gt (fun ht => hx ⟨h,ht⟩)
  rcases le_or_gt p.2.1 L with he | he
  · have hm := rawArm_final hp hb hc u hu'
    simp only [hw, zero_add, spacelike] at hm ⊢
    rw [sub_sq_comm p.2.1] at hm ⊢
    exact hm.trans_le (add_le_add le_rfl
      (pow_le_pow_left₀ (sub_nonneg.mpr he) (sub_le_sub_right hL _) _))
  have ha := abs_lt.mp (rawArm_overhang hp hb hc he)
  apply add_pos_of_pos_of_nonneg _ (sq_nonneg _)
  rcases hu with rfl | rfl
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr ha.2) (sub_neg.mpr hv.2)
  · exact mul_pos (sub_pos.mpr ha.1) (sub_pos.mpr hv.1)

end UniqueCFT.Geometry.Pulse
end
