module

public import UniqueCFT.Lattice.Curve.Piecewise
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Opposing cones from a uniform pair of tangent balls. Any chord
that crosses the interface meets both closures at some intermediate
point. The tangent balls there preclude a short chord whose direction
points strictly into the wrong side. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Set Metric Narrow Geometry.Kelvin Planar PlanePartition

variable {U W V : Set ℂ} {q e z w : ℂ} {l a b t : ℝ}

private theorem short_chord (he : ‖e‖ = 1) (hb : b ≤ 1) (ht : 0 < t)
    (hd : dist w (z+t • e) < b/4*t) : dist w z ≤ 2*t := by
  have hh : dist (z+t • e) z = t := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_pos ht]
  linarith only [dist_triangle w (z+t • e) z,hd,hh,mul_le_of_le_one_left ht.le hb,ht]

private theorem no_crossing (h : PlanePartition U W V) (he : ‖e‖ = 1)
    (ha : 0 < a) (hb : b ∈ Ioc 0 1) (hi : ∀ z ∈ ball q l, z ∉ closure U → z ∈ V)
    (hr : ∀ p ∈ closure U ∩ closure V, p ∈ ball q l →
      ∃ n, BallAt U p n a ∧ b ≤ dot n (-e))
    (hz : z ∈ closure U) (hw : w ∈ closure V)
    (h₁ : z ∈ ball q l) (h₂ : w ∈ ball q l)
    (ht : t ∈ Ioo 0 (a*b/16)) (hd : dist w (z+t • e) < b/4*t) : False := by
  have hs := (convex_ball q l).segment_subset h₁ h₂
  have hh : segment ℝ z w ⊆ closure U ∪ closure V := by
    intro x hx
    by_cases hu : x ∈ closure U
    · exact .inl hu
    exact .inr (subset_closure (hi x (hs hx) hu))
  obtain ⟨p,hp,hm⟩ := isPreconnected_closed_iff.mp (convex_segment z w).isPreconnected
    _ _ isClosed_closure isClosed_closure hh ⟨z,left_mem_segment ..,hz⟩ ⟨w,right_mem_segment ..,hw⟩
  obtain ⟨n,hn,hb'⟩ := hr p hm (hs hp)
  have hc : closure U ⊆ (ball (p+a • n) a)ᶜ :=
    closure_minimal (disjoint_left.mp hn.outside.symm) isOpen_ball.isClosed_compl
  have hu := hn.upper (x := p) (d := 0) (m := 0) (y := z) ha
    (by rw [zero_smul,add_zero]) (half_pos ha).le ha.le
    (by rw [add_zero]; exact le_of_not_gt fun h => hc hz (mem_ball.mpr h))
  have hv := hn.lower_zero ha (show w ∉ U from fun hu =>
    disjoint_left.mp (away_closure h.left h.left_right) hu hw)
  have hd' := (le_abs_self _).trans (dot_bound n (w-(z+t • e)))
  rw [hn.unit,one_mul,← dist_eq_norm,dot_sub,dot_add,dot_smul] at hd'
  rw [dot_sub] at hu hv
  rw [show dot n (-e) = -dot n e by simp [dot]] at hb'
  have hl : dist z w ≤ 2*t := (dist_comm _ _).trans_le (short_chord he hb.2 ht.1 hd)
  have hk {x : ℂ} (hx : dist p x ≤ dist z w) : 1/a * ‖x-p‖^2 < b/4*t := by
    rw [one_div,← div_eq_inv_mul,div_lt_iff₀ ha]
    have hsq : ‖x-p‖^2 ≤ (2*t)^2 := pow_le_pow_left₀ (norm_nonneg _)
      (by rw [←dist_eq_norm,dist_comm]; exact hx.trans hl) 2
    linarith only [hsq,mul_lt_mul_of_pos_right ht.2 ht.1]
  have hz' := hk (mem_closedBall.mp (segment_subset_closedBall_left z w hp))
  have hw' := hk (mem_closedBall.mp (segment_subset_closedBall_right z w hp))
  linarith only [hu,hv,hd',hd,hz',hw',mul_le_mul_of_nonneg_left hb' ht.1.le,mul_pos hb.1 ht.1]

theorem RegularPoint.of_balls (h : PlanePartition U W V)
    (he : ‖e‖ = 1) (hl : 0 < l) (ha : 0 < a) (hb : b ∈ Ioc 0 1)
    (hi : ∀ z ∈ ball q l, z ∉ closure U → z ∈ V)
    (hr : ∀ p ∈ closure U ∩ closure V, p ∈ ball q l →
      ∃ n, BallAt U p n a ∧ b ≤ dot n (-e)) : RegularPoint U V q := by
  let r := min (l/8) (a*b/32)
  have hp : 0 < r := lt_min (by linarith only [hl]) (by linarith only [mul_pos ha hb.1])
  have h₁ : 8*r ≤ l := by linarith only [show r ≤ l/8 from min_le_left _ _]
  have h₂ : 2*r ≤ a*b/16 := by linarith only [show r ≤ a*b/32 from min_le_right _ _]
  have hi' : ball q r ⊆ ball q l := ball_subset_ball (by linarith only [hp,h₁])
  have hk : 0 < b/4 := by linarith only [hb.1]
  have hm : ‖-e‖ = 1 := by rw [norm_neg,he]
  refine ⟨r,b/4,e,a,b,⟨hp,hk,he,?_⟩,⟨hp,hk,hm,?_⟩,ha,hb,
    fun z hz => hi z (hi' hz),fun p hP hh => hr p hP (hi' hh)⟩
  · rintro z ⟨hz,hz'⟩ t ht w hw
    have hd := mem_ball.mp hw
    have hw' : w ∈ ball q l := mem_ball.mpr (by
      linarith only [h₁,ht.2,mem_ball.mp hz',dist_triangle w z q,short_chord he hb.2 ht.1 hd])
    by_contra hn
    exact no_crossing h he ha hb hi hr hz (subset_closure (hi w hw' hn))
      (ball_subset_ball (by linarith only [h₁,hp]) hz') hw' ⟨ht.1,ht.2.trans_le h₂⟩ hd
  rintro z ⟨hz,hz'⟩ t ht w hw
  have hd := mem_ball.mp hw
  have hw' : w ∈ ball q l := mem_ball.mpr (by
    linarith only [h₁,ht.2,mem_ball.mp hz',dist_triangle w z q,short_chord hm hb.2 ht.1 hd])
  have hd' : dist z (w+t • e) < b/4*t := by
    rw [smul_neg,←sub_eq_add_neg,dist_eq_norm,sub_sub_eq_add_sub] at hd
    rwa [dist_comm,dist_eq_norm]
  by_contra hn
  have hu : w ∈ closure U := by_contra fun hh => hn (subset_closure (hi w hw' hh))
  exact no_crossing h he ha hb hi hr hu hz hw'
    (ball_subset_ball (by linarith only [h₁,hp]) hz') ⟨ht.1,ht.2.trans_le h₂⟩ hd'

end UniqueCFT.Entropy.Sweep.Curve
end
