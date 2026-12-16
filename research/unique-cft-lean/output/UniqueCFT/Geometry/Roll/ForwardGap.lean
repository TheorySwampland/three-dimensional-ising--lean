module

public import UniqueCFT.Geometry.Roll.ForwardMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Strict separation for both pairs of closed wings. The shrinking
straight sweep exits the original disk only to the right of the
line with first coordinate equal to the radial contraction rate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Set Metric Real

variable {d ψ x κ k h : ℝ} {z : ℂ}

theorem linear_right (hκ : κ ∈ Icc 0 1) (hz : z ∈ linear κ h) : κ < z.re := by
  obtain ⟨⟨s,hs,he⟩,ho⟩ := hz
  rw [mem_closedBall_zero_iff,not_le] at ho
  have hp : 0 < s := hs.1.lt_of_ne fun hw => by
    subst s
    simp only [Complex.ofReal_zero,dist_zero_right,mul_zero,sub_zero] at he
    exact ho.not_ge he.le
  have hl := pow_lt_pow_left₀ he dist_nonneg (show 2 ≠ 0 by decide)
  have hr := pow_lt_pow_left₀ ho zero_le_one (show 2 ≠ 0 by decide)
  have hb := pow_le_pow_left₀ (mul_nonneg hκ.1 hp.le)
    (mul_le_of_le_one_left hp.le hκ.2) 2
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.ofReal_re,
    Complex.sub_im,Complex.ofReal_im] at hl
  rw [Complex.sq_norm,Complex.normSq_apply] at hr
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [hl,hr,hb]

theorem rear_right_bound (hd : d ∈ Icc (3/2) 3) (hp : ψ ≤ 2*π/3)
    (hx : |x| ≤ 1/32) (hz : z ∈ g x '' rear d ψ) : z.re ≤ 113*|x| := by
  have hw := mem_closedBall_zero_iff.mp (image_rear_bound hd hx ψ hz)
  obtain ⟨v,hv,rfl⟩ := hz
  have ht := rear_bound hd (subset_closure hv)
  have hm := g_mul (image_rear_den hd hx (subset_closure hv))
  have he : g x v - v = (x:ℂ)*(1-v*g x v) := by
    linear_combination hm
  have hn : ‖g x v - v‖ ≤ 113*|x| := by
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm (113:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one,norm_mul]
    linarith only [mul_le_mul ht hw (norm_nonneg _) (by norm_num)]
  have hl := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hn)
  rw [Complex.sub_re] at hl
  linarith only [hl,rear_left hd hp (subset_closure hv)]

theorem real_gap {A B : Set ℂ} {u v : ℝ}
    (ha : ∀ z ∈ A, u < z.re) (hb : ∀ z ∈ B, z.re ≤ v) (hv : v < u) :
    Disjoint (closure A) (closure B) := by
  have ha' : closure A ⊆ {z : ℂ | u ≤ z.re} := closure_minimal
    (fun z hz => (ha z hz).le) (isClosed_le continuous_const Complex.continuous_re)
  have hb' : closure B ⊆ {z : ℂ | z.re ≤ v} := closure_minimal
    (fun z hz => hb z hz) (isClosed_le Complex.continuous_re continuous_const)
  exact disjoint_left.mpr fun _ hz hy => hv.not_ge (le_trans (ha' hz) (hb' hy))

theorem linear_gap (hd : d ∈ Icc (3/2) 3) (hp : ψ ≤ 2*π/3) (hκ : κ ∈ Ioc 0 1)
    (hx : x ∈ Ioc 0 (κ/2048)) :
    Disjoint (closure (linear κ h)) (closure (g x '' rear d ψ)) := by
  have hx' : |x| ≤ 1/32 := by rw [abs_of_pos hx.1]; linarith only [hx.2,hκ.2]
  refine real_gap (fun _ hz => linear_right ⟨hκ.1.le,hκ.2⟩ hz)
    (fun _ hz => rear_right_bound hd hp hx' hz) ?_
  rw [abs_of_pos hx.1]
  linarith only [hx.2,hκ.1]

theorem front_gap (hd : d ∈ Icc (3/2) 3) (hp : ψ ≤ 2*π/3)
    (hx : x ∈ Ioo 0 (1/8)) (hk : 0 ≤ k) (hh : k+h ≤ x/2) :
    Disjoint (closure (front d k h)) (closure (g (-x) '' rear d ψ)) := by
  refine real_gap (v := -x)
    (fun _ hz => front_right (by linarith only [hd.1]) hk
      (by linarith only [hx.2,hh]) hz) ?_ (by linarith only [hh,hx.1])
  rintro _ ⟨z,hz,rfl⟩
  exact rear_shift hd hp hx (subset_closure hz)

end UniqueCFT.Geometry.Roll
end
