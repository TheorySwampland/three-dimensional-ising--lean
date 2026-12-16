module

public import UniqueCFT.Analysis.Rigidity.Newton.Interpolation
public import UniqueCFT.Analysis.Rigidity.Newton.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform comparison of the two physical angles after restoring
their radial factors. No lower bound on a gap between tracks is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Metric

namespace Envelope

variable {x y r s : ℝ}

theorem radial_source (hr : 0 ≤ r) (hy : y ∈ Icc (-1:ℝ) 1) :
    r*|x-y| ≤ |r*x-s*y| + |r-s| := by
  rw [show r*|x-y| = |r*(x-y)| by rw [abs_mul,abs_of_nonneg hr],
    show r*(x-y) = r*x-s*y-(r-s)*y by ring]
  refine (abs_sub _ _).trans (add_le_add_right ?_ _)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hy)

private theorem radial_first (hr : 0 ≤ r) (hy : y ∈ Icc (-1:ℝ) 1) :
    |r*x-s*y| ≤ r*|x-y| + |r-s| := by
  rw [show r*x-s*y = r*(x-y)+(r-s)*y by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hr]
  exact add_le_add_right (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hy)) _

theorem radial_target (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    |r*x-s*y| ≤ min r s*|x-y| + |r-s| := by
  rcases le_total r s with h|h
  · rw [min_eq_left h]
    exact radial_first hr hy
  rw [min_eq_right h,abs_sub_comm,abs_sub_comm x y,abs_sub_comm r s]
  exact radial_first hs hx

end Envelope

namespace Regular

variable {E : Type*} [NormedAddCommGroup E] {B : Finset (Track E)}
    {a : E} {r K : ℝ} (h : Regular B a r K) {u v u' v' : E × ℝ}
    {x x' m D : ℝ}

include h

theorem map_estimate (hm : 0 ≤ m) (hd : 0 ≤ D)
    (hi : ∀ β ∈ B, m*|β u-β u'| ≤ K*D) (ho : ∀ β ∈ B, m*|β v-β v'| ≤ K*D)
    (hx : m*|x-x'| ≤ K*D) :
    m*|h.map u v x-h.map u' v' x'| ≤ 3*K^2*D := by
  unfold map lower upper
  apply Envelope.clamp hm
  · apply Envelope.sup h.nonempty hm
    intro β hb
    exact (Envelope.cone hm h.one hd (ho β hb) (Envelope.ramp hm (hi β hb) hx)).1
  · have ht := mul_nonneg (zero_le_one.trans h.one) hd
    linarith only [hx,ht,le_mul_of_one_le_left ht h.one]
  apply Envelope.inf h.nonempty hm
  intro β hb
  exact (Envelope.cone hm h.one hd (ho β hb) (Envelope.ramp hm hx (hi β hb))).2

theorem track_estimate (hu : Domain a r u) (hu' : Domain a r u')
    (hm : m ≤ min u.2 u'.2) (hd : dist u.1 u'.1 + |u.2-u'.2| ≤ D) :
    ∀ β ∈ B, m*|β u-β u'| ≤ K*D := by
  intro β hb
  exact (mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans
    ((h.lip β hb _ hu.1 _ hu'.1 _ hu.2 _ hu'.2).trans
      (mul_le_mul_of_nonneg_left hd (zero_le_one.trans h.one)))

theorem map_lip (hu : Domain a r u) (hv : Domain a r v) (hl : v.2 ≤ u.2)
    (hu' : Domain a r u') (hv' : Domain a r v') (hl' : v'.2 ≤ u'.2)
    (hx : x ∈ Icc (-1:ℝ) 1) (hx' : x' ∈ Icc (-1:ℝ) 1) :
    |v.2 * h.map u v x - v'.2 * h.map u' v' x'| ≤
      8*K^2*(dist u.1 u'.1 + |u.2-u'.2| + |u.2*x-u'.2*x'| + dist v.1 v'.1 + |v.2-v'.2|) := by
  let D := dist u.1 u'.1 + |u.2-u'.2| + |u.2*x-u'.2*x'| + dist v.1 v'.1 + |v.2-v'.2|
  let m := min v.2 v'.2
  have hm : 0 ≤ m := le_min hv.2.1.le hv'.2.1.le
  have hlr : m ≤ min u.2 u'.2 := min_le_min hl hl'
  have hs := dist_nonneg (x := u.1) (y := u'.1)
  have ht := dist_nonneg (x := v.1) (y := v'.1)
  have hh := abs_nonneg (u.2-u'.2)
  have hn := abs_nonneg (v.2-v'.2)
  have hq := abs_nonneg (u.2*x-u'.2*x')
  have hd : 0 ≤ D := by unfold D; linarith only [hs,ht,hh,hn,hq]
  have hi : dist u.1 u'.1 + |u.2-u'.2| ≤ D := by unfold D; linarith only [ht,hn,hq]
  have ho : dist v.1 v'.1 + |v.2-v'.2| ≤ D := by unfold D; linarith only [hs,hh,hq]
  have ha : m*|x-x'| ≤ K*D := by
    refine (mul_le_mul_of_nonneg_right (hlr.trans (min_le_left _ _)) (abs_nonneg _)).trans ?_
    refine (Envelope.radial_source (s := u'.2) hu.2.1.le hx').trans ?_
    refine le_trans ?_ (le_mul_of_one_le_left hd h.one)
    unfold D
    linarith only [hs,ht,hn]
  have hc := h.map_estimate hm hd (h.track_estimate hu hu' hlr hi)
    (h.track_estimate hv hv' le_rfl ho) ha
  refine (Envelope.radial_target hv.2.1.le hv'.2.1.le (h.map_mem hu hv hl hx)
    (h.map_mem hu' hv' hl' hx')).trans ?_
  change m*|h.map u v x-h.map u' v' x'| + |v.2-v'.2| ≤ 8*K^2*D
  have h₁ := le_mul_of_one_le_left hd h.one
  have h₂ := le_mul_of_one_le_left (hd.trans h₁) h.one
  linarith only [hc,hd,ho,ht,h₁,h₂]

end Regular
end UniqueCFT.Rigidity.Newton
end
