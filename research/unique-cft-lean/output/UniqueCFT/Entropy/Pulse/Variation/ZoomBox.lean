module

public import UniqueCFT.Entropy.Pulse.Variation.Zoom
public import UniqueCFT.Entropy.Pulse.Variation.ZoomClear
public import UniqueCFT.Geometry.Pulse.Short.AffineBox
import Mathlib.Tactic.Linarith

/-!
# A common rectangular opening in the local frame

Choose the physical height before the transverse width. The latter
may then shrink to zero without any additional cost or slope condition
on the moving profile. The other rail and the two end arcs remain
outside the opening by compactness.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Wedge PulseWord Set Metric

variable {R h τ k : ℝ} {s : Speed R h τ k} {l p q r : Path}
    {i : Bool} {a b x c γ w : ℝ} {z : Point}

theorem unzoom_interior (R : ℝ) (i : Bool) (x c : ℝ) (hw : 0 < w) (hγ : w ≤ γ)
    (hR : γ ≤ R) (hz : z ∈ develop (Short.box w)) :
    unzoom R i x c (w/γ) z ∈ ball (edgePoint R i x c) γ ∧
    |(unzoom R i x c (w/γ) z).2.2| < R := by
  have ht := hw.trans_le hγ
  have hu : 0 < z.1 ∧ z.1 < w := by
    have h : (⟨z.2.1,z.1⟩ : ℂ) ∈ shadow z := by rw [mem_shadow]; simp [spacelike,plane]
    exact (hz h).2
  have hv : 0 < z.2.2 ∧ z.2.2 < w := (hz (foot_mem z)).2
  have hx : |z.2.1| < γ := (abs_lt.mpr (hz (foot_mem z)).1).trans_le hγ
  have h₁ : 0 < z.1*(w/γ) := mul_pos hu.1 (div_pos hw ht)
  have h₂ : z.1*(w/γ) < γ :=
    (mul_le_of_le_one_right hu.1.le ((div_le_one ht).mpr hγ)).trans_lt (hu.2.trans_le hγ)
  have h₃ : 0 < z.2.2/(w/γ) := div_pos hv.1 (div_pos hw ht)
  have h₄ : z.2.2/(w/γ) < γ := by
    rw [div_lt_iff₀ (div_pos hw ht),mul_div_cancel₀ _ ht.ne']
    exact hv.2
  constructor
  · rw [mem_ball,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff]
    refine ⟨?_,?_,?_⟩
    · cases i <;> simp only [unzoom,edgePoint,Real.dist_eq,orient_true,orient_false] <;>
        exact abs_lt.mpr ⟨by linarith only [h₃,h₄],by linarith only [h₃,h₄]⟩
    · simpa only [unzoom,edgePoint,Real.dist_eq,add_sub_cancel_right] using hx
    · cases i <;> simp only [unzoom,edgePoint,Real.dist_eq,orient_true,orient_false] <;>
        exact abs_lt.mpr ⟨by linarith only [h₁,h₂],by linarith only [h₁,h₂]⟩
  · cases i <;> simp only [unzoom,orient_true,orient_false,abs_neg] <;>
      exact abs_lt.mpr ⟨by linarith only [hR,h₂,h₁],by linarith only [h₁]⟩

theorem unzoom_body {f : Shape} {g : Profile} {σ : ℝ} (ht : 0 < σ)
    (hc : unzoom R i x c σ z ∈ clear (middlePiece R h τ k p f) i)
    (hu : |(unzoom R i x c σ z).2.2| < R)
    (he : ∀ y ∈ Icc 0 (offset R h τ k p i), g y = f i y)
    (hz : z ∈ region (focus x c σ g)) :
    unzoom R i x c σ z ∈ (middlePiece R h τ k p f).body := by
  refine RailPiece.mem_body.mpr ⟨⟨hu,hc.1,hc.2.1⟩,?_⟩
  rintro y (hy|hy)
  · exact hc.2.2 _ (Or.inl hy)
  obtain ⟨j,t,ht',rfl⟩ := mem_iUnion.mp hy
  by_cases hj : j = i
  · subst j
    rw [middle_span] at ht'
    have h : zoom R i x c σ ((middlePiece R h τ k p f).side i t) =
        Short.profileEdge (focus x c σ g) (t-x) := by
      simp only [zoom,boost,RailPiece.side,middlePiece,orient_twice,sub_self,zero_div,
        sub_sub_cancel,Short.profileEdge,focus,sub_add_cancel,he t ht']
    rw [← zoom_spacelike i x c ht,zoom_unzoom i x c ht,h]
    exact Short.region_test hz _
  have hb : j = !i := by cases j <;> cases i <;> first | rfl | exact (hj rfl).elim
  subst j
  exact hc.2.2 _ (Or.inr (mem_image_of_mem _ ht'))

theorem zoom_box (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (j : Index s p q) (i : Bool) (t : ℝ)
    (hI : Icc a b ⊆ Ioo 0 (offset R h τ k p i)) :
    ∃ d : ℝ, 0 < d ∧ ∀ γ : ℝ, 0 < γ → γ ≤ d → ∃ W : ℝ, 0 < W ∧
      ∀ w x c : ℝ, 0 < w → w ≤ W → x ∈ Icc a b → t ≤ c → c ≤ j.val i x →
      ∀ m : Index s p q, m.val (!i) = j.val (!i) → ∀ g : Profile,
      (∀ y ∈ Icc 0 (offset R h τ k p i), g y = m.val i y) →
      Short.AffineRemote w (focus x c (w/γ) g) →
      develop (Short.box w) ⊆ zoom R i x c (w/γ) '' (middlePiece R h τ k p m.val).body := by
  obtain ⟨d,hd,hu⟩ := uniform_clear he hw j i t hI
  refine ⟨min R d,lt_min s.radius hd,fun γ hγ hγ' => ⟨γ,hγ,?_⟩⟩
  intro w x c hw' hwγ hx ht hc m hm g hg hA z hz
  obtain ⟨hR,hδ⟩ := le_min_iff.mp hγ'
  obtain ⟨hz',hb⟩ := unzoom_interior R i x c hw' hwγ hR hz
  have hcl := hu x c hx ht hc (ball_subset_ball hδ hz')
  rw [← clear_fixed R h τ k p hm] at hcl
  have hpos := div_pos hw' hγ
  exact ⟨_,unzoom_body hpos hcl hb hg (hA.box_region hz),zoom_unzoom i x c hpos z⟩

end UniqueCFT.Entropy.Pulse.Variation
end
