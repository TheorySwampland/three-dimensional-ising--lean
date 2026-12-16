module

public import UniqueCFT.Entropy.Splice.Compact
import Mathlib.Tactic.Linarith

/-! The two refined backward wings still cover every unused site.
Near the fixed anchors this follows from the true circular extensions.
The tail cutoff is postponed until both assignments are fixed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Anchor Set Metric Geometry.Collar.Chart

def refuge (g : Bend) (r b : ℝ) := behind g r b ∪ sphere (pole r) r

def retain (g : Bend) (r b : ℝ) := free g r \ g.flip (refuge g r b)

variable {g : Bend} {r b : ℝ} {z : ℂ}

private theorem admit (hh : z ∈ reserveWing r b) (hk : z - pole r ∈ retreat g r) :
    z ∈ refuge g r b := hh.imp (fun hu => ⟨hu,hk⟩) id

namespace Guard
variable (h : Guard g r b)
include h

private theorem bottom' (hz : z ∈ free g r) (hx : z.re ∈ Icc (-2*g.X) (2*g.X))
    (hy : -5*r/4 ≤ z.im) : -g.d/2 ≤ z.im := by
  by_contra! ha
  have h₁ := mul_nonneg (sub_nonneg.mpr hy)
    (neg_nonneg.mpr (show z.im ≤ 0 by linarith only [ha,g.radius]))
  have h₂ := sq_le_sq' (a := z.re) (b := 2*g.X)
    (by linarith only [hx.1]) hx.2
  have h₃ := mul_lt_mul_of_pos_left ha h.reserve.pos
  linarith only [h.outside hz,h₁,h₂,h₃,h.deep,sq_nonneg g.X]

private theorem down (hz : z ∈ free g r) (hy : z.im < -5*r/4) : z ∈ refuge g r b := by
  have hm : r/2 ≤ ‖z‖ := le_trans (by linarith only [hy,h.reserve.pos] : r/2 ≤ -z.im)
    ((neg_le_abs _).trans (Complex.abs_im_le_norm z))
  apply admit (h.remote hz hm)
  refine Or.inr (Or.inr (Or.inl ?_))
  simp only [Complex.sub_im,pole]
  linarith only [hy]

private theorem close (hz : z ∈ free g r) (hx : -g.d/8 ≤ z.re) (hx' : z.re ≤ g.X/2)
    (hl : -g.d/2 ≤ z.im) (hu : z.im ≤ g.d/2) : z ∈ refuge g r b := by
  have hx₀ : z.re ≤ 0 := le_of_not_gt fun hp =>
    free_middle hz hp (by linarith only [hx',g.wide]) hl hu
  have hy : z.im < 0 := lt_of_not_ge fun hh =>
    free_avoid hz (g.edge.outside z (by linarith only [hx,g.radius]) hx₀ hh hu)
  have hx₁ : z.re < 0 := hx₀.lt_of_ne fun hh => by
    have ht := h.outside hz
    rw [hh] at ht
    linarith only [ht,mul_neg_of_pos_of_neg
      (show 0 < z.im + 2*r by linarith only [h.thickness,hl,g.radius]) hy]
  refine admit (h.on_left hz hx') (Or.inr (Or.inl ⟨?_,translated_cap.mpr ?_⟩))
  · simpa only [Complex.sub_re,pole,sub_zero] using hx₁
  rcases lt_or_ge (-g.Y) z.im with he|he
  · have ht : dist z (pole (7*g.T/8)) < 7*g.T/8 := lt_of_not_ge fun hh =>
      hz (Or.inr (Or.inl (g.outer (by linarith only [hx,g.radius]) hx₀ he hu hh)))
    exact pole_mono (by linarith only [g.total]) ht (by linarith only [g.total])
  have hs : g.X^2 ≤ 2*g.T*g.Y := by
    rw [g.span,g.rise,mul_pow]
    nlinarith only [congrArg (fun x => g.T^2*x) (Real.sin_sq_add_cos_sq g.α),
      mul_nonneg (sq_nonneg g.T) (sq_nonneg (1-Real.cos g.α))]
  have h₁ := sq_le_sq' (a := z.re) (b := g.d/8)
    (by linarith only [hx]) (by linarith only [hx₀,g.radius])
  have h₂ := sq_le_sq' (a := z.im) (b := g.d/2)
    (by linarith only [hl]) hu
  have h₃ := pow_le_pow_left₀ (show 0 ≤ 48*g.d by linarith only [g.radius]) g.narrow 2
  rw [← sq_lt_sq₀ dist_nonneg g.total.le]
  linarith only [pole_dist z g.T,hs,h₁,h₂,h₃,mul_le_mul_of_nonneg_left he g.total.le,
    sq_pos_of_pos g.radius]

private theorem choose (hz : z ∈ free g r) (hx : z.re ≤ g.X/2) :
    z ∈ refuge g r b ∨ g.rev z ∈ refuge g r b := by
  rcases lt_or_ge z.re (-g.d/8) with hl|hl
  · exact .inl (admit (h.on_left hz hx) (.inl (by simpa only [Complex.sub_re,pole,sub_zero] using hl)))
  rcases lt_or_ge z.im (-5*r/4) with hh|hh
  · exact .inl (h.down hz hh)
  rcases lt_or_ge (g.rev z).im (-5*r/4) with hu|hu
  · exact .inr (h.down (free_rev hz) hu)
  have hw := h.bottom' (free_rev hz) (by
    change g.X-z.re ∈ _
    constructor <;> linarith only [hl,hx,g.narrow,g.radius]) hu
  change -g.d/2 ≤ -g.Y-z.im at hw
  exact .inl (h.close hz hl hx
    (h.bottom' hz (by constructor <;> linarith only [hl,hx,g.narrow,g.radius]) hh)
    (by linarith only [hw,g.high]))

theorem cover_tight : free g r ⊆ refuge g r b ∪ g.flip (refuge g r b) := by
  intro z hz
  rcases le_total z.re (g.X/2) with hx|hx
  · exact h.choose hz hx
  have hv := h.choose (free_rev hz) (show g.X-z.re ≤ g.X/2 by linarith only [hx])
  rw [Layout.rev_rev] at hv
  exact hv.symm

theorem retain_cover : retain g r b ⊆ refuge g r b :=
  fun _ hz => (h.cover_tight hz.1).resolve_right hz.2

theorem window_retain : Window (retain g r b) := by
  have hm := ((g.window_active.measurable.union (g.window_filled r).measurable).union
    (g.window_far r).measurable).compl
  have ht := ((behind_open g r b).measurableSet.union
    (show MeasurableSet (sphere (pole r) r) from isClosed_sphere.measurableSet)).preimage g.measurable_rev
  refine ⟨hm.diff ht,(flip_window g (window_ball 0 (6*r))).bounded.subset ?_⟩
  intro z hz
  change dist (g.rev z) 0 < 6*r
  rw [dist_zero_right]
  apply lt_of_not_ge
  intro ha
  have he := norm_le_norm_sub_add (g.rev z) (pole r)
  have hp : ‖pole r‖ ≤ r := (Complex.norm_le_abs_re_add_abs_im _).trans (by
    simp only [pole,abs_zero,zero_add,abs_neg,abs_of_pos h.reserve.pos,le_refl])
  exact hz.2 (admit (h.remote (free_rev hz.1) (by linarith only [ha,h.reserve.pos]))
    (.inr (.inr (.inr (by linarith only [ha,he,hp,h.reserve.pos])))))

end Guard
end UniqueCFT.Entropy.Sweep.Splice
end
