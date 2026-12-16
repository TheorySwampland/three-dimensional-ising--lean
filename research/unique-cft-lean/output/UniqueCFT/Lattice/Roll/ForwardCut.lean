module

public import UniqueCFT.Lattice.Roll.ForwardTwin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A positive buffer across each transverse cut. The annulus gives
the lower height bound and strict curvature gives the upper bound,
even after enlarging the cut by twice the common separation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll.Twin

open Set Metric Real Entropy.Sweep Entropy.Sweep.ArcLoop Entropy.Sweep.Curve

variable {η ρ : ℝ} {U V : Set ℂ} {i o : Bool} {z w : ℂ} (p : Twin η ρ U V)

include p

theorem keep_band (hz : z ∈ p.rail.keep i) :
    |bent η z| ≤ 3*ρ/2 ∧ 1-ρ/2 ≤ ‖z‖ ∧ ‖z‖ < 1 := by
  have ha : 0 < orient i (bent η z) := hz.1.2.2
  have hx : |bent η z| ≤ 3*ρ/2 := by
    rw [← abs_orient i,abs_of_pos ha]
    exact hz.2
  refine ⟨hx,?_⟩
  rcases hz.1.1 with (hu|hv)|hb
  · exact False.elim (by linarith only [(p.first z hu).1,le_abs_self (bent η z),hx,p.pos])
  · exact False.elim (by linarith only [(p.second z hv).1,neg_le_abs (bent η z),hx,p.pos])
  refine ⟨le_of_not_gt fun hw => hb.2 ⟨mem_ball_zero_iff.mpr hw,?_⟩,mem_ball_zero_iff.mp hb.1⟩
  rw [← p.joint_eq]
  exact hz.1.2.1

theorem keep_height (hz : z ∈ p.rail.keep i) (ho : 0 ≤ up o z) :
    1-3*ρ/2 < high η o z ∧ high η o z < 1 := by
  obtain ⟨hx,hl,hu⟩ := p.keep_band hz
  have hn : 0 ≤ high η o z := by
    have ha := abs_le.mp ((abs_mul η z.re).trans_le
      (mul_le_mul p.tilt ((Complex.abs_re_le_norm z).trans hu.le) (abs_nonneg _) (by norm_num)))
    have hb := (angle_eq p.tilt o z).2
    have he := mul_nonneg (Real.sqrt_nonneg (1-η^2)) ho
    by_contra! hm
    have hs := norm_le_axes (angle η o) o z
    rw [← bent_eq p.tilt ho] at hs
    change ‖z‖ ≤ _ + |high η o z| at hs
    rw [abs_of_neg hm] at hs
    linarith only [hs,hx,hl,p.small,ha.2,hb,he]
  have he := near_arc p.pos (show 8*ρ ≤ 1-ρ/2 by linarith only [p.small]) hn
    (show |bent η z| ≤ 2*ρ by linarith only [hx,p.pos])
    ((pow_le_pow_left₀ (by linarith only [p.small] : 0 ≤ 1-ρ/2) hl 2).trans_eq
      (bent_height p.tilt ho).symm)
  exact ⟨by linarith only [he],
    (le_abs_self _).trans_lt ((height_le_norm _ _ _).trans_lt hu)⟩

theorem restore (ho : 0 ≤ up o z) (ha : 0 < orient i (bent η z))
    (hb : orient i (bent η z) < 3*ρ) (hl : 1-2*ρ < high η o z)
    (hu : high η o z < 1) (hn : z ∉ p.rail.joint) :
    z ∈ p.rail.ends i ∪ p.rail.seam := by
  have hd : ρ ≤ ‖outerFrame (angle η o) 1 ρ o z‖ :=
    le_of_not_gt fun he => hn (p.in_joint (o := o) (mem_ball_zero_iff.mpr he))
  rcases hd.eq_or_lt with he|he
  · have hm := rim_mem_portSeam he.symm
    cases o
    · exact Or.inr (Or.inl hm)
    exact Or.inr (Or.inr hm)
  rw [bent_eq p.tilt ho] at ha hb
  have hx : |high η o z-(1-ρ)| < ρ := abs_lt.mpr
    ⟨by linarith only [hl],by linarith only [hu]⟩
  exact Or.inl (p.in_ends (o := o) ⟨ha,hb,hx,he⟩)

theorem retained (i : Bool) : p.rail.keep i ⊆ p.rail.ends i ∪ p.rail.seam := by
  intro z hz
  obtain ⟨o,ho⟩ := up_choice z
  obtain ⟨hl,hu⟩ := p.keep_height hz ho
  have hx : orient i (bent η z) ≤ 3*ρ/2 := hz.2
  exact p.restore ho hz.1.2.2 (by linarith only [hx,p.pos])
    (by linarith only [hl,p.pos]) hu hz.1.2.1

theorem buffer (i : Bool) :
    thickening (2*p.rail.δ) (p.rail.cut i) ⊆ p.rail.ends i ∪ p.rail.seam := by
  intro w hw
  obtain ⟨z,hz,hd⟩ := mem_thickening_iff.mp hw
  change dist w z < 2*(ρ^2/200) at hd
  have ht : 5*ρ/4 ≤ orient i (bent η z) := hz.2
  have hv : orient i (bent η z) ≤ 3*ρ/2 := hz.1.2
  have hx : ρ ≤ |bent η z| := by
    rw [← abs_orient i]
    linarith only [le_abs_self (orient i (bent η z)),ht,p.pos]
  obtain ⟨o,ho⟩ := up_choice z
  obtain ⟨hl,hu⟩ := p.keep_height hz.1 ho
  have hb := (p.keep_band hz.1).2.2
  have hy := away_apex_two p.pos (by linarith only [p.small] : 8*ρ ≤ 1)
    (by norm_num) hx ((bent_height p.tilt ho).trans_le (pow_le_pow_left₀ (norm_nonneg _) hb.le 2))
  have hh := abs_le.mp (height_dist (angle η o) o w z)
  change -dist w z ≤ high η o w - high η o z ∧ high η o w - high η o z ≤ dist w z at hh
  have hm : 1-2*ρ < high η o w := by linarith only [hh.1,hd,p.tiny_gap,p.pos,hl]
  have hl' := dist_triangle w z 0
  rw [dist_zero_right,dist_zero_right] at hl'
  have hu' : 0 ≤ up o w :=
    le_trans (by norm_num : (0:ℝ) ≤ 1/2) (high_up p.tilt
      (by linarith only [hm,p.small]) (by linarith only [hl',hd,hb,p.small,p.tiny_gap])).le
  have hd' : |orient i (bent η w) - orient i (bent η z)| ≤ dist w z := by
    rw [orient_dist]
    exact bent_dist p.tilt _ _
  have hv' : ρ < orient i (bent η w) := by
    linarith only [(abs_le.mp hd').1,hd,p.tiny_gap,ht,p.pos]
  refine p.restore hu' (p.pos.trans hv') ?_ hm ?_ ?_
  · linarith only [(abs_le.mp hd').2,hd,p.tiny_gap,hv,p.pos]
  · linarith only [hh.2,hy,hd]
  intro he
  have hq := p.width he
  rw [← abs_orient i] at hq
  exact hv'.not_ge ((le_abs_self _).trans hq)

theorem valid : p.rail.Valid where
  bound _ := p.first_ball
  inlet z hz := lt_of_lt_of_le (by linarith only [p.pos]) (p.first z hz).1
  outlet z hz := lt_of_le_of_lt (p.second z hz).1 (by linarith only [p.pos])
  left := p.left
  right := p.right
  hole _ := p.inside
  deep := p.deep
  middle := p.middle
  narrow _ := p.width
  axis _ := p.axis
  retained := p.retained
  buffer := p.buffer
  ends := p.apart
  groups := p.groups

end UniqueCFT.Geometry.Roll.Twin
end
