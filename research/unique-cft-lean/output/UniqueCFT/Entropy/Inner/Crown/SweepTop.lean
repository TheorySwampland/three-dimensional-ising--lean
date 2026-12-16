module

public import UniqueCFT.Entropy.Inner.Crown.SweepNest
public import UniqueCFT.Entropy.Inner.Crown.SweepPatch
import Mathlib.Tactic.Linarith

/-! Above the horizontal line of tangency, the upper boundary of
every rounded polygon is that of its stadium. The angle of the
supporting normal on either cap is recovered from the height. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Crown.Layout

open Set Real UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Geometry.Polygon

variable {n : ℕ} {N b e r : ℝ} {g : Layout} {z : ℂ}

theorem Track.upper_stadium (h : g.Track n N b e) (hr : r ∈ Icc b e)
    (hz : z ∈ g.body n r) (hy : 0 ≤ z.im) : z ∈ g.stadium r := by
  have hn := h.large
  have hp := h.pos hr
  have ht : (0:ℝ) ∈ Icc 0 (turn n) := ⟨le_rfl,(turn_pos (by omega : 0 < n)).le⟩
  have hv : z.im + r*g.c < r := by
    simpa only [sin_zero,cos_zero,zero_mul,one_mul,zero_add] using h.support hr hz true ht
  have hn' := add_nonneg hy (mul_nonneg hp.le g.c_pos.le)
  have ha : |z.im + r*g.c| < r := (abs_of_nonneg hn').trans_lt hv
  obtain ⟨θ,hθ,he⟩ := (show z.im + r*g.c ∈ (fun t => r*cos t) '' Ioo 0 π by
    rw [cos_image hp]; exact abs_lt.mp ha)
  have hθ' : θ ≤ angle n := by
    by_contra! hlt
    have hc := mul_lt_mul_of_pos_left
      (cos_lt_cos_of_nonneg_of_le_pi (angle_bounds hn).1.le hθ.2.le hlt) hp
    rw [← h.cosine] at hc
    linarith only [hc,he,hy]
  have hu : θ ∈ Icc 0 (turn n) := by
    rw [angle_turn] at hθ'
    exact ⟨hθ.1.le,by linarith only [hθ.1,hθ']⟩
  have hw (j : Bool) : axis j z.re - (g.X-r*g.s) < chord r (z.im + r*g.c) := by
    have hs := h.support hr hz j hu
    rw [← he] at hs ⊢
    rw [chord_capPoint hp.le (Ioo_subset_Icc_self hθ)]
    refine lt_of_mul_lt_mul_left ?_ (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
    linarith only [hs,congrArg (fun x => r*x) (sin_sq_add_cos_sq θ)]
  have hl := hw false
  have hh := hw true
  simp only [axis,Bool.false_eq_true,↓reduceIte] at hl hh
  simp only [stadium,mem_ofPred_eq,mem_tube,Complex.sub_im,Complex.sub_re,
    anchor,span,sub_neg_eq_add]
  exact ⟨ha,by linarith only [hl],by linarith only [hh]⟩

theorem Track.history_stadium (h : g.Track n N b e) (hr : r ∈ Icc b e) :
    g.history b r ⊆ g.stadium r :=
  union_subset (stadium_mono hr.1 (h.space hr)) inter_subset_right

theorem Track.history_outer (h : g.Track n N b e) (hr : r ∈ Icc b e)
    (ha : g.body n r ⊆ g.envelope) :
    g.body n r ⊆ g.history b r ∪ g.outerPart b := by
  intro w hw
  by_cases hb : w ∈ g.stadium b
  · exact Or.inl (Or.inl hb)
  have he := And.intro (ha hw) hb
  by_cases hx : |w.re| ≤ g.X
  · by_cases hy : 0 ≤ w.im
    · exact Or.inl (Or.inr ⟨⟨he,hx,hy⟩,h.upper_stadium hr hw hy⟩)
    have hz : w.im < -(4*g.d) := by
      by_contra! hl
      exact hb (h.band_stadium ⟨le_rfl,h.ordered⟩ hx
        (by linarith only [hl,g.d_pos]) (lt_of_not_ge hy))
    exact Or.inr ⟨he,Or.inr hz⟩
  exact Or.inr ⟨he,Or.inl (lt_of_not_ge hx)⟩

theorem Track.upper_area (h : g.Track n N b e) (ha : g.body n e ⊆ g.envelope) :
    g.area n b e ⊆ g.upperPart b := by
  rintro _ ⟨⟨r,θ⟩,⟨hr,hθ⟩,rfl⟩
  dsimp only at hr hθ ⊢
  have hn := h.large
  have hr' := Ioo_subset_Icc_self hr
  have hi := tip_enters (h.pos hr') hr.2 h.valid (h.speed_pos hθ)
  have ht := stadium_body (by omega : 0 < n) h.valid hi
  refine ⟨⟨ha ht,fun hb => ?_⟩,h.tip_inside hr' hθ⟩
  exact h.tip_not_body r hθ (stadium_body (by omega : 0 < n) (h.space hr')
    (stadium_mono hr.1.le (h.space hr') hb))

theorem Track.area_window (h : g.Track n N b e) (ha : g.body n e ⊆ g.envelope) :
    Window (g.area n b e) :=
  ⟨h.area_measurable,(g.window_upperPart b).bounded.subset (h.upper_area ha)⟩

end UniqueCFT.Geometry.Crown.Layout
end
