module

public import UniqueCFT.Entropy.Loop.Corner.Pivot
public import UniqueCFT.Entropy.Half.Tip
import Mathlib.Tactic.Linarith

/-! A vertical slit below the two pivots separates the advancing
region from the receding flanks. The same pair of pivots controls
the distance from this slit to the exterior of the upper graph. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner.Pivot

open Set

def wing (T : ℝ) (t : ℝ → ℝ) :=
  {z : ℂ | z ∈ roof T t ∧ 0 < room T z.re ∧ -2 * room T z.re < z.im}

def slit (T : ℝ) (t : ℝ → ℝ) :=
  {z : ℂ | z ∈ roof T t ∧ -3*T ≤ z.im ∧ z.im ≤ -2 * |room T z.re|}

def tips (T : ℝ) : Finset ℂ := {Complex.mk T 0, Complex.mk (-T) 0}

variable {T : ℝ} {b t : ℝ → ℝ} {z w : ℂ}

theorem tips_card (T : ℝ) : (tips T).card ≤ 2 :=
  (Finset.card_insert_le _ _).trans (by simp)

theorem Fits.added_wing (h : Fits T b t) : added T b t ⊆ wing T t := by
  intro z hz
  have hx := hz.1
  have hy := (h.inside z.re hx).1.trans hz.2.1
  exact ⟨h.added_roof hz,hx,by linarith only [hx,hy]⟩

theorem wing_slit (T : ℝ) (t : ℝ → ℝ) : Disjoint (wing T t) (slit T t) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨_,hx,hy⟩ ⟨_,_,hz⟩
  rw [abs_of_pos hx] at hz
  exact hy.not_ge hz

theorem near_tip (T : ℝ) (z : ℂ) :
    ∃ p ∈ tips T, ‖z-p‖ ≤ |room T z.re| + |z.im| := by
  rcases le_total 0 z.re with hx | hx
  · refine ⟨Complex.mk T 0, by simp [tips], ?_⟩
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [Complex.sub_re,Complex.sub_im,sub_zero,room,abs_of_nonneg hx,abs_sub_comm z.re T]
    exact le_rfl
  · refine ⟨Complex.mk (-T) 0, by simp [tips], ?_⟩
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [Complex.sub_re,Complex.sub_im,sub_zero,room,abs_of_nonpos hx,sub_neg_eq_add,
      add_comm T z.re]
    exact le_rfl

private theorem near (T : ℝ) (z w : ℂ) :
    (room T z.re - ‖z-w‖ ≤ room T w.re ∧ room T w.re ≤ room T z.re + ‖z-w‖) ∧
    (z.im - ‖z-w‖ ≤ w.im ∧ w.im ≤ z.im + ‖z-w‖) := by
  have hr := Complex.abs_re_le_norm (z-w)
  have hi := Complex.abs_im_le_norm (z-w)
  rw [Complex.sub_re] at hr
  rw [Complex.sub_im,abs_le] at hi
  have hx := abs_le.mp ((abs_abs_sub_abs_le_abs_sub z.re w.re).trans hr)
  unfold room
  exact ⟨by constructor <;> linarith only [hx.1,hx.2],
    by constructor <;> linarith only [hi.1,hi.2]⟩

private theorem close_box (hx : |room T z.re| ≤ 2*T) (hy : |z.im| ≤ 3*T)
    (hw : ‖z-w‖ < T) : w ∈ box T := by
  obtain ⟨⟨h₁,_⟩,h₂,h₃⟩ := near T z w
  have h₀ := norm_nonneg (z-w)
  constructor
  · obtain ⟨hx,_⟩ := abs_le.mp hx
    unfold room at hx h₁
    linarith only [hx,h₁,h₀,hw]
  · obtain ⟨hy,hy'⟩ := abs_le.mp hy
    rw [abs_lt]
    constructor <;> linarith only [hy,hy',h₂,h₃,h₀,hw]

theorem Fits.wing_bound (h : Fits T b t) (hz : z ∈ wing T t) :
    |room T z.re| + |z.im| ≤ 3 * room T z.re := by
  obtain ⟨⟨_,hu⟩,hx,hy⟩ := hz
  have hp := hu.le.trans (h.inside z.re hx).2.2
  have hq : |z.im| ≤ 2 * room T z.re := abs_le.mpr ⟨by linarith only [hy],hp⟩
  rw [abs_of_pos hx]
  linarith only [hq]

theorem Fits.wing_far (h : Fits T b t) (hz : z ∈ wing T t)
    (hw : w ∉ buffer T b t ∨ w ∈ roof T t \ (wing T t ∪ slit T t)) :
    room T z.re ≤ ‖z-w‖ := by
  by_contra! hc
  have hx := hz.2.1
  have hu : room T z.re ≤ T := sub_le_self _ (abs_nonneg _)
  have hy := h.wing_bound hz
  rw [abs_of_pos hx] at hy
  obtain ⟨⟨hr,_⟩,hi,_⟩ := near T z w
  have hp : 0 < room T w.re := by linarith only [hc,hr]
  rcases hw with hw | ⟨hw,hn⟩
  · exact hw ⟨close_box (by rw [abs_of_pos hx]; linarith only [hx,hu])
      (by linarith only [hy,hx,hu]) (hc.trans_le hu),fun hne => False.elim (hp.not_ge hne)⟩
  · apply hn
    rcases lt_or_ge (-2 * room T w.re) w.im with hq | hq
    · exact Or.inl ⟨hw,hp,hq⟩
    · exact Or.inr ⟨hw,by linarith only [hi,hc,hz.2.2,hu],by rwa [abs_of_pos hp]⟩

theorem slit_bound (hz : z ∈ slit T t) :
    |room T z.re| + |z.im| ≤ 5*T := by
  have h₀ := abs_nonneg (room T z.re)
  rw [abs_of_nonpos (by linarith only [hz.2.2,h₀] : z.im ≤ 0)]
  linarith only [hz.2.1,hz.2.2,h₀]

theorem Fits.slit_far (h : Fits T b t) (hz : z ∈ slit T t) (hw : w ∉ roof T t) :
    |room T z.re| + |z.im| ≤ 6 * ‖z-w‖ := by
  rcases le_or_gt T ‖z-w‖ with hh | hh
  · linarith only [slit_bound hz,hh,norm_nonneg (z-w)]
  have h₀ := abs_nonneg (room T z.re)
  have h₁ : z.im ≤ 0 := by linarith only [hz.2.2,h₀]
  have hb : w ∈ box T := close_box (by linarith only [hz.2.1,hz.2.2,h₀])
    (by rw [abs_of_nonpos h₁]; linarith only [hz.2.1]) hh
  have ha : t w.re ≤ w.im := le_of_not_gt fun he => hw ⟨hb,he⟩
  obtain ⟨⟨hr,_⟩,_,hi⟩ := near T z w
  rw [abs_of_nonpos h₁]
  rcases le_or_gt (room T w.re) 0 with hx | hx
  · linarith only [neg_le_abs (room T z.re),hz.2.2,(h.outside w.re hx).1,ha,hr,hi]
  · linarith only [hz.2.2,(h.inside w.re hx).2.1,ha,hi,norm_nonneg (z-w)]

end UniqueCFT.Entropy.Sweep.Shoulder.Corner.Pivot
end
