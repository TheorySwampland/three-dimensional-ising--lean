module

public import UniqueCFT.Lattice.Curve.Flex
public import UniqueCFT.Lattice.Roll.ForwardWindow
public import UniqueCFT.Lattice.Roll.ForwardSide
import Mathlib.Tactic.Linarith

/-! Perturbing both transverse thresholds preserves the physical
terminal disks. All tests below are in the original folded coordinate,
where the enlarged retained band still lies within the cap estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll.Twin

open Set Metric Narrow Entropy.Sweep Entropy.Sweep.ArcLoop Entropy.Sweep.Curve

variable {η ρ a b : ℝ} {U V : Set ℂ} {i o : Bool} {z : ℂ}
  {allowed : ℝ → Prop} {admit : Gate → Set ℂ → Set ℂ → Set ℂ → Prop}
  (q : Twin η ρ U V) (h : q.rail.Bend a b)

include q h

theorem flex_band (hz : z ∈ q.rail.wing i) (hv : q.rail.coord i z ≤ b)
    (ho : 0 ≤ up o z) :
    1-3*ρ/2 < high η o z ∧ high η o z < 1 ∧ ‖z‖ < 1 := by
  have ha : 0 < orient i (bent η z) := hz.2.2
  have hx : |bent η z| ≤ 7*ρ/4 := by
    rw [← abs_orient i,abs_of_pos ha]
    exact hv.trans h.high
  have hb : z ∈ ball (0:ℂ) 1 \ hole η ρ := by
    rcases hz.1 with (hu|ht)|hb
    · exact False.elim (by linarith only [(q.first z hu).1,le_abs_self (bent η z),hx,q.pos])
    · exact False.elim (by linarith only [(q.second z ht).1,neg_le_abs (bent η z),hx,q.pos])
    exact hb
  have hu := mem_ball_zero_iff.mp hb.1
  have hl : 1-ρ/2 ≤ ‖z‖ :=
    le_of_not_gt fun hh => q.outside_inner hz (mem_ball_zero_iff.mpr hh)
  have hn : 0 ≤ high η o z := by
    have ha := abs_le.mp ((abs_mul η z.re).trans_le
      (mul_le_mul q.tilt ((Complex.abs_re_le_norm z).trans hu.le) (abs_nonneg _) (by norm_num)))
    have he := mul_nonneg (Real.sqrt_nonneg (1-η^2)) ho
    by_contra! hm
    have hs := norm_le_axes (angle η o) o z
    rw [← bent_eq q.tilt ho] at hs
    change ‖z‖ ≤ _ + |high η o z| at hs
    rw [abs_of_neg hm] at hs
    linarith only [hs,hx,hl,q.small,ha.2,(angle_eq q.tilt o z).2,he]
  have he := near_arc q.pos (show 8*ρ ≤ 1-ρ/2 by linarith only [q.small]) hn
    (show |bent η z| ≤ 2*ρ by linarith only [hx,q.pos])
    ((pow_le_pow_left₀ (by linarith only [q.small] : 0 ≤ 1-ρ/2) hl 2).trans_eq
      (bent_height q.tilt ho).symm)
  exact ⟨by linarith only [he],(le_abs_self _).trans_lt
    ((height_le_norm _ _ _).trans_lt hu),hu⟩

theorem flex_retained (i : Bool) :
    (q.rail.flex h).keep i ⊆ q.rail.ends i ∪ q.rail.seam := by
  rw [LineCut.flex_keep]
  rintro z ⟨hz,hb⟩
  obtain ⟨o,ho⟩ := up_choice z
  obtain ⟨hl,hu,_⟩ := q.flex_band h hz hb ho
  have hx : orient i (bent η z) ≤ 7*ρ/4 := hb.trans h.high
  exact q.restore ho hz.2.2 (by linarith only [hx,q.pos])
    (by linarith only [hl,q.pos]) hu hz.2.1

theorem flex_buffer (i : Bool) :
    thickening (2*q.rail.δ) ((q.rail.flex h).cut i) ⊆ q.rail.ends i ∪ q.rail.seam := by
  rw [LineCut.flex_cut]
  intro w hw
  obtain ⟨z,⟨hz,ha,hb⟩,hd⟩ := mem_thickening_iff.mp hw
  change dist w z < 2*(ρ^2/200) at hd
  have ht : 5*ρ/4 ≤ orient i (bent η z) := h.low.trans ha
  have hv : orient i (bent η z) ≤ 7*ρ/4 := hb.trans h.high
  have hx : ρ ≤ |bent η z| := by
    rw [← abs_orient i]
    linarith only [le_abs_self (orient i (bent η z)),ht,q.pos]
  obtain ⟨o,ho⟩ := up_choice z
  obtain ⟨hl,_,hn⟩ := q.flex_band h hz hb ho
  have hy := away_apex_two q.pos (by linarith only [q.small] : 8*ρ ≤ 1)
    (by norm_num) hx ((bent_height q.tilt ho).trans_le (pow_le_pow_left₀ (norm_nonneg _) hn.le 2))
  have hh := abs_le.mp (height_dist (angle η o) o w z)
  change -dist w z ≤ high η o w - high η o z ∧ high η o w - high η o z ≤ dist w z at hh
  have hm : 1-2*ρ < high η o w := by linarith only [hh.1,hd,q.tiny_gap,q.pos,hl]
  have hl' := dist_triangle w z 0
  rw [dist_zero_right,dist_zero_right] at hl'
  have hu' : 0 ≤ up o w :=
    le_trans (by norm_num : (0:ℝ) ≤ 1/2) (high_up q.tilt
      (by linarith only [hm,q.small]) (by linarith only [hl',hd,hn,q.small,q.tiny_gap])).le
  have hd' : |orient i (bent η w) - orient i (bent η z)| ≤ dist w z := by
    rw [orient_dist]
    exact bent_dist q.tilt _ _
  have hv' : ρ < orient i (bent η w) := by
    linarith only [(abs_le.mp hd').1,hd,q.tiny_gap,ht,q.pos]
  refine q.restore hu' (q.pos.trans hv') ?_ hm ?_ ?_
  · linarith only [(abs_le.mp hd').2,hd,q.tiny_gap,hv,q.pos]
  · linarith only [hh.2,hy,hd]
  intro he
  have hq := q.width he
  rw [← abs_orient i] at hq
  exact hv'.not_ge ((le_abs_self _).trans hq)

theorem flex_valid : (q.rail.flex h).Valid :=
  q.valid.flex h (q.flex_retained h) (q.flex_buffer h)

theorem flex_regions (hu : CurveCover (frontier U)) (hv : CurveCover (frontier V)) :
    (q.rail.flex h).gate.Regions :=
  (q.flex_valid h).regions hu hv (Reverse.cover_diff disk_curve q.hole_cover) q.hole_cover
    (h.level (bent_line q.tilt)) (fun k _ => q.port_cover (ray k))
    (fun i k _ => q.half_cover (ray k) i)

theorem flex_regular (ha : allowed ρ) (hu : CurveCover (frontier U)) (hv : CurveCover (frontier V))
    (had : admit (q.rail.flex h).gate (ball 0 1) U V) :
    RegularBridge allowed admit (ball 0 1) U V :=
  .split (q.rail.flex h).gate (q.flex_valid h).cuts (q.flex_valid h).opens q.seam_cover
    (q.flex_regions h hu hv) had (fun k _ => regular_terminal q.pos ha η (ray k))

end UniqueCFT.Geometry.Roll.Twin
end
