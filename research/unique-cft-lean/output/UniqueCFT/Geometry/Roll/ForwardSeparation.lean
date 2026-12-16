module

public import UniqueCFT.Geometry.Roll.Forward
public import UniqueCFT.Geometry.Roll.ExteriorRear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The growth speed of the moving radius costs only an additive
displacement of the angular cutoff. Consequently the transformed rear
and the growing forward wing have a common positive separation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Set Metric Real

variable {κ k d ψ h x : ℝ} {z : ℂ}

theorem front_right (hd : 1 ≤ d) (hk : 0 ≤ k) (hh : k+h ≤ 1) (hz : z ∈ front d k h) :
    -(k+h) < z.re := by
  obtain ⟨⟨s,hs,he⟩,ho⟩ := hz
  rw [mem_closedBall_zero_iff,not_le] at ho
  have hp : 0 < s := hs.1.lt_of_ne fun hm => by
    subst s
    simp only [zero_div,neg_zero,center_zero,dist_zero_right,mul_zero,add_zero] at he
    exact ho.not_ge he.le
  have hu : k+s ≤ 1 := (add_le_add_right hs.2 _).trans hh
  have h₁ : s ≤ 1 := by linarith only [hu,hk]
  have hl : dist z (s:ℂ) < 1+(k+s)*s := by
    have hc := center_linear hd hp.le h₁
    rw [← dist_eq_norm] at hc
    exact (dist_triangle z (center d (-(s/d))) (s:ℂ)).trans_lt (by linarith only [hc,he])
  have ht := pow_lt_pow_left₀ hl dist_nonneg (show 2 ≠ 0 by decide)
  have hn := pow_lt_pow_left₀ ho zero_le_one (show 2 ≠ 0 by decide)
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.ofReal_re,
    Complex.sub_im,Complex.ofReal_im] at ht
  rw [Complex.sq_norm,Complex.normSq_apply] at hn
  have hb := pow_le_pow_left₀ (mul_nonneg (add_nonneg hk hp.le) hp.le)
    (mul_le_of_le_one_left hp.le hu) 2
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [ht,hn,hb,mul_le_mul_of_nonneg_right hs.2 hp.le]

theorem front_rear_apart (hd : d ∈ Icc (3/2) 3) (hp : ψ ≤ 2*π/3)
    (hx : x ∈ Ioo 0 (1/8)) (hk : 0 ≤ k) (hh : k+h ≤ x/2)
    {y : ℂ} (hz : z ∈ front d k h) (hy : y ∈ g (-x) '' rear d ψ) :
    x/2 < dist z y := by
  obtain ⟨v,hv,rfl⟩ := hy
  have h₁ := front_right (by linarith only [hd.1]) hk (by linarith only [hx.2,hh]) hz
  have h₂ := rear_shift hd hp hx (subset_closure hv)
  rw [dist_eq_norm]
  refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
  apply lt_of_lt_of_le _ (le_abs_self _)
  rw [Complex.sub_re]
  linarith only [h₁,h₂,hh]

theorem front_rear_disjoint (hd : d ∈ Icc (3/2) 3) (hp : ψ ≤ 2*π/3)
    (hx : x ∈ Ioo 0 (1/8)) (hk : 0 ≤ k) (hh : k+h ≤ x/2) :
    Disjoint (front d k h) (g (-x) '' rear d ψ) := by
  refine disjoint_left.mpr fun z hz hy => ?_
  have hs := front_rear_apart hd hp hx hk hh hz hy
  rw [dist_self] at hs
  exact (half_pos hx.1).not_gt hs

theorem forward_old_disk (d k h : ℝ) : Disjoint (ball (0:ℂ) 1) (front d k h) :=
  disjoint_left.mpr fun _ hz hy => hy.2 (ball_subset_closedBall hz)

theorem rear_old_disk (hd : d ∈ Icc (3/2) 3) (hx : x ∈ Ioo 0 (1/8)) :
    Disjoint (ball (0:ℂ) 1) (g (-x) '' rear d ψ) := by
  refine disjoint_left.mpr ?_
  rintro _ hz ⟨z,hy,rfl⟩
  have hh : |-x| < 1 := by rw [abs_neg,abs_of_pos hx.1]; linarith only [hx.2]
  have hu := (g_mem hh (rear_den hd hx (subset_closure hy))).mp (mem_ball_zero_iff.mp hz)
  exact hy.2 (mem_closedBall_zero_iff.mpr hu.le)

end UniqueCFT.Geometry.Roll
end
