module

public import UniqueCFT.Entropy.Inner.Crown.SweepSupport
public import UniqueCFT.Geometry.Crown.SweepChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two endpoints move at unit speed. Every earlier stadium is
contained in every later one. At a positive normal speed, even the
moving boundary is strictly inside at each later time. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Crown.Layout

open Set Real Metric UniqueCFT.Entropy.Sweep Inner Inner.Polygon
open UniqueCFT.Geometry.Polygon

variable {n : ℕ} {N b e r t θ : ℝ} {g : Layout} {z : ℂ}

private theorem clamp (ht : 0 ≤ t) (hr : t ≤ r) (hx : |θ| ≤ r) :
    ∃ y : ℝ, |y| ≤ t ∧ |θ-y| ≤ r-t := by
  refine ⟨max (-t) (min t θ),abs_le.mpr ⟨le_max_left _ _,
    max_le (by linarith only [ht]) (min_le_left _ _)⟩,?_⟩
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  rw [abs_le]
  exact ⟨by rw [le_sub_comm]; exact max_le (by linarith only [hl]) (min_le_of_right_le
    (by linarith only [hr])),
    by rw [sub_le_comm]; exact le_max_of_le_right (le_min (by linarith only [hu])
      (by linarith only [hr]))⟩

private theorem stadium_at (hx : r*g.s ≤ g.X) :
    z ∈ g.stadium r ↔ ∃ x : ℝ, |x| ≤ g.X-r*g.s ∧
      dist z (Complex.mk x (-(r*g.c))) < r := by
  change z - g.anchor r ∈ tube r (-(g.span r)) 0 ↔ _
  rw [mem_tube_iff_exists (a := -(g.span r)) (neg_nonpos.mpr (mul_nonneg zero_le_two (sub_nonneg.mpr hx)))]
  have he (x : ℝ) : ‖z - g.anchor r - (x:ℂ)‖ =
      dist z (Complex.mk (x+(g.X-r*g.s)) (-(r*g.c))) := by
    rw [dist_eq_norm,sub_sub]
    congr 2
    apply Complex.ext <;> simp [anchor,add_comm]
  constructor
  · rintro ⟨x,hx',hd⟩
    rw [he] at hd
    refine ⟨_,?_,hd⟩
    unfold span at hx'
    exact abs_le.mpr ⟨by linarith only [hx'.1], by linarith only [hx'.2]⟩
  · rintro ⟨x,hx',hd⟩
    refine ⟨x-(g.X-r*g.s),?_,?_⟩
    · unfold span
      obtain ⟨hl,hu⟩ := abs_le.mp hx'
      exact ⟨by linarith only [hl], by linarith only [hu]⟩
    · rwa [he,sub_add_cancel]

theorem stadium_mono (hrt : r ≤ t) (hx : t*g.s ≤ g.X) : g.stadium r ⊆ g.stadium t := by
  have hh := mul_le_mul_of_nonneg_right hrt g.sine
  intro w hw
  obtain ⟨x,hx',hd⟩ := (stadium_at (hh.trans hx)).mp hw
  obtain ⟨y,hy,hd'⟩ := clamp (sub_nonneg.mpr hx) (sub_le_sub_left hh _) hx'
  refine (stadium_at hx).mpr ⟨y,hy,?_⟩
  let p := Complex.mk x (-(r*g.c))
  let q := Complex.mk y (-(t*g.c))
  have hl : (x-y)^2 ≤ ((t-r)*g.s)^2 := by
    rw [← sq_abs (x-y)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hd'.trans_eq (by ring)) 2
  have hm : dist p q ≤ t-r := by
    rw [← sq_le_sq₀ dist_nonneg (sub_nonneg.mpr hrt),dist_eq_norm,Complex.sq_norm,
      Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    change (x-y)*(x-y) + (-(r*g.c) - -(t*g.c))*(-(r*g.c) - -(t*g.c)) ≤ _
    linarith only [hl,congrArg (fun u => (t-r)^2*u) g.unit]
  refine (dist_triangle w p q).trans_lt ?_
  change dist w p < r at hd
  linarith only [hd,hm]

theorem tip_sub_anchor (g : Layout) (r θ : ℝ) : g.tip r θ - g.anchor r = capPoint r 0 θ := by
  apply Complex.ext <;> simp only [Complex.sub_re,Complex.sub_im,tip_re,tip_im,anchor,
    capPoint_re,capPoint_im] <;> ring

theorem tip_enters (hr : 0 < r) (hrt : r < t) (hx : t*g.s ≤ g.X) (hθ : 0 < g.speed θ) :
    g.tip r θ ∈ g.stadium t := by
  have he : dist (g.tip r θ) (g.anchor t)^2 =
      t^2 - 2*r*(t-r)*g.speed θ := by
    rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      tip_re,tip_im,anchor,speed]
    dsimp only
    linear_combination (t-r)^2 * g.unit + r^2 * sin_sq_add_cos_sq θ
  apply (stadium_at hx).mpr
  refine ⟨g.X - t*g.s, (abs_of_nonneg (sub_nonneg.mpr hx)).le,?_⟩
  change dist (g.tip r θ) (g.anchor t) < t
  rw [← sq_lt_sq₀ dist_nonneg (hr.trans hrt).le,he]
  exact sub_lt_self _ (mul_pos (mul_pos (mul_pos two_pos hr) (sub_pos.mpr hrt)) hθ)

theorem Track.tip_not_body (h : g.Track n N b e) (r : ℝ) (hθ : θ ∈ Ioo 0 (cut n)) :
    g.tip r θ ∉ g.body n r := by
  have hn := h.large
  have hu : θ ≤ turn n := by
    have he := cut_lt hn hθ
    rw [angle_turn] at he
    linarith only [hθ.1,he]
  change g.tip r θ - g.anchor r ∉ rounded n (g.span r) r
  rw [tip_sub_anchor,capPoint_normal]
  exact arc_outside ⟨hθ.1.le,hu⟩ _ _

theorem Track.tip_inside (h : g.Track n N b e) (hr : r ∈ Icc b e) (hθ : θ ∈ Ioo 0 (cut n)) :
    |(g.tip r θ).re| ≤ g.X ∧ 0 ≤ (g.tip r θ).im := by
  have he := cut_lt h.large hθ
  have hp := h.pos hr
  have hu := (angle_bounds h.large).2.1
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1.le
    (he.le.trans (hu.trans (half_le_self pi_pos.le)))
  have ht : sin θ ≤ g.s := h.sine ▸ sin_le_sin_of_le_of_le_pi_div_two
    (cut_small h.large hθ).1 hu he.le
  have hc : g.c ≤ cos θ := h.cosine ▸
    cos_le_cos_of_nonneg_of_le_pi hθ.1.le (hu.trans (half_le_self pi_pos.le)) he.le
  rw [tip_re,tip_im]
  exact ⟨abs_le.mpr ⟨by linarith only [h.space hr,mul_nonneg hp.le hs,g.X_pos],
    by linarith only [mul_le_mul_of_nonneg_left ht hp.le]⟩,
    mul_nonneg hp.le (sub_nonneg.mpr hc)⟩

end UniqueCFT.Geometry.Crown.Layout
end
