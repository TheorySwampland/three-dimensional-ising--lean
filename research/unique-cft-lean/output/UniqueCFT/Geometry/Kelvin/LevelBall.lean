module

public import UniqueCFT.Geometry.Kelvin.Level
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two tangent comparison disks of uniform radius along a smooth
implicit curve in the plane. The comparison is local, so any
additional boundary components outside the chart are permitted. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Kelvin

open Set Metric Filter
open scoped Topology

variable {U : Set ℂ} {f : ℂ → ℝ} {q p n y : ℂ} {a C r : ℝ}

private theorem inside_tangent (hn : ‖n‖ = 1) (hy : y ∈ ball (p-a • n) a) :
    ‖y-p‖^2 + 2*a*dot n (y-p) < 0 := by
  have he := pow_lt_pow_left₀ (mem_ball.mp hy) dist_nonneg (by decide : 2 ≠ 0)
  rw [dist_eq_norm,sub_sub_eq_add_sub,add_sub_right_comm,norm_add_normal_sq hn] at he
  linarith only [he]

private theorem outside_tangent (hn : ‖n‖ = 1) (hy : y ∈ ball (p+a • n) a) :
    ‖y-p‖^2 - 2*a*dot n (y-p) < 0 := by
  have he := pow_lt_pow_left₀ (mem_ball.mp hy) dist_nonneg (by decide : 2 ≠ 0)
  rw [dist_eq_norm,sub_add_eq_sub_sub,sub_eq_add_neg (y-p),←neg_smul,norm_add_normal_sq hn] at he
  linarith only [he]

theorem ballAt_of_level (h : FirstOrder f (closedBall q r) C)
    (hh : ∀ z ∈ ball q r, z ∈ U ↔ f z < 0)
    (hp : p ∈ ball q (r/2)) (hz : f p = 0) (hv : 0 < ‖gradient f p‖)
    (ha : 0 < a) (hr : a ≤ r/4) (hc : 2*a*C ≤ ‖gradient f p‖) :
    BallAt U p (levelNormal f p) a := by
  have hn := levelNormal_unit hv
  have hp' : p ∈ closedBall q r :=
    ball_subset_closedBall (ball_subset_ball (by linarith only [ha,hr]) hp)
  have near (z : ℂ) (he : dist z p = a) (y : ℂ) (hy : y ∈ ball z a) : y ∈ ball q r := by
    have hm := mem_ball.mp hp
    rw [mem_ball] at hy ⊢
    linarith only [dist_triangle y p q,dist_triangle y z p,he,hy,hm,hr]
  have ht (y : ℂ) (hy : y ∈ ball q r) :
      |f y - ‖gradient f p‖ * dot (levelNormal f p) (y-p)| ≤ C * ‖y-p‖^2 := by
    rw [levelNormal_dot hv]
    simpa only [hz,sub_zero,dist_eq_norm] using h.error p hp' y (ball_subset_closedBall hy)
  refine ⟨hn,?_,disjoint_left.mpr ?_⟩
  · intro y hy
    have he : dist (p-a • levelNormal f p) p = a := by
      rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,hn,
        mul_one,Real.norm_eq_abs,abs_of_pos ha]
    have hm := near _ he y hy
    apply (hh y hm).mpr
    apply neg_of_mul_neg_right _ (mul_pos two_pos ha).le
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (ht y hm)).2 (mul_pos two_pos ha).le,
      mul_lt_mul_of_pos_left (inside_tangent hn hy) hv,
      mul_le_mul_of_nonneg_right hc (sq_nonneg ‖y-p‖)]
  intro y hy hu
  have he : dist (p+a • levelNormal f p) p = a := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,hn,mul_one,Real.norm_eq_abs,abs_of_pos ha]
  have hm := near _ he y hy
  have hf := (hh y hm).mp hu
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (ht y hm)).1 (mul_pos two_pos ha).le,
    mul_lt_mul_of_pos_left (outside_tangent hn hy) hv,
    mul_le_mul_of_nonneg_right hc (sq_nonneg ‖y-p‖),
    mul_neg_of_pos_of_neg (mul_pos two_pos ha) hf]

theorem uniform_level (hf : ContDiff ℝ 2 f) (hq : fderiv ℝ f q ≠ 0)
    (hu : ∀ᶠ z in 𝓝 q, z ∈ U ↔ f z < 0) :
    ∃ l a : ℝ, 0 < l ∧ 0 < a ∧ ‖levelNormal f q‖ = 1 ∧
      ∀ p ∈ ball q l, f p = 0 →
        BallAt U p (levelNormal f p) a ∧ 1/2 ≤ dot (levelNormal f p) (levelNormal f q) := by
  obtain ⟨hq',hv⟩ := levelNormal_near hf hq
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp (hu.and hv)
  obtain ⟨C,hC,h⟩ := level_estimate hf q r
  obtain ⟨a,ha,hu'⟩ := exists_between (show 0 < min (r/4) (‖gradient f q‖/(4*(C+1))) by positivity)
  obtain ⟨ha',ha''⟩ := lt_min_iff.mp hu'
  have hk := (lt_div_iff₀ (by positivity : 0 < 4*(C+1))).mp ha''
  refine ⟨r/2,a,half_pos hr,ha,levelNormal_unit hq',?_⟩
  intro p hp hz
  obtain ⟨hl,hd⟩ := (hh (ball_subset_ball (half_le_self hr.le) hp)).2
  exact ⟨ballAt_of_level h (fun z he => (hh he).1) hp hz ((half_pos hq').trans hl) ha ha'.le
    (by linarith only [hk,hl,ha]),hd.le⟩

end UniqueCFT.Geometry.Kelvin
end
