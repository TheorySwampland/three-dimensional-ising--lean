module

public import UniqueCFT.Analysis.Rigidity.Newton.CoverMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Include both fixed endpoints among the candidates. The closest
candidate still has small value by the twofold angular comparison. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Metric Filter
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E} {L U : ℝ} {m n : ℕ} {f : (E × ℝ) × ℝ → ℝ}

theorem power_short {C M t x : ℝ} (hM : 1 ≤ M) (hC : 1 ≤ C) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hu : x ≤ M) (hn : 0 < n) (hm : m ≤ n) (h : x^m ≤ C*t) :
    x ≤ (M^n*C)*t^((n:ℝ)⁻¹) := by
  have h₁ : 1 ≤ M^n*C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM) hC
  have hp : x^n ≤ (M^n*C)*t := by
    rw [mul_assoc,← Nat.sub_add_cancel hm, pow_add x,Nat.sub_add_cancel hm]
    exact mul_le_mul ((pow_le_pow_left₀ hx hu (n-m)).trans
      (pow_le_pow_right₀ hM (Nat.sub_le _ _))) h (pow_nonneg hx _) (pow_nonneg (zero_le_one.trans hM) _)
  have h₂ : (n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  have he := Real.rpow_le_rpow (pow_nonneg hx n) hp (show 0 ≤ (n:ℝ)⁻¹ by positivity)
  rw [Real.pow_rpow_inv_natCast hx hn.ne',Real.mul_rpow (zero_le_one.trans h₁) ht] at he
  exact he.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le h₁ h₂)
    (Real.rpow_nonneg ht _))

namespace Pattern

variable (p : Pattern f a L U m)

def angular : Finset (Track E) :=
  insert (fun _ => L) (insert (fun _ => U) p.B)

theorem angular_left : (fun _ => L) ∈ p.angular := Finset.mem_insert_self _ _

theorem angular_right : (fun _ => U) ∈ p.angular :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

theorem angular_mem {b : Track E} (hb : b ∈ p.B) : b ∈ p.angular :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hb)

theorem angular_branch (b : Track E) (hb : b ∈ p.angular) : Branch b a := by
  simp only [angular,Finset.mem_insert] at hb
  rcases hb with rfl | rfl | h
  · exact ⟨1,one_pos,analyticAt_const⟩
  · exact ⟨1,one_pos,analyticAt_const⟩
  exact p.branch b h

theorem angular_at (hLU : L < U) (b : Track E) (hb : b ∈ p.angular) :
    b (a,0) ∈ Icc L U := by
  simp only [angular,Finset.mem_insert] at hb
  rcases hb with rfl | rfl | h
  · exact left_mem_Icc.mpr hLU.le
  · exact right_mem_Icc.mpr hLU.le
  exact Ioo_subset_Icc_self (p.inside b h)

theorem angular_inside (hLU : L < U) :
    ∃ δ > (0:ℝ), ∀ y ∈ ball a δ, ∀ r ∈ Ioc (0:ℝ) δ,
      ∀ b ∈ p.angular, b (y,r) ∈ Icc L U := by
  obtain ⟨η,hη,δ,hδ,hi⟩ := p.margin
  refine ⟨δ,hδ,?_⟩
  intro y hy r hr b hb
  simp only [angular,Finset.mem_insert] at hb
  rcases hb with rfl | rfl | h
  · exact left_mem_Icc.mpr hLU.le
  · exact right_mem_Icc.mpr hLU.le
  obtain ⟨hl,hu⟩ := hi y hy r hr b h
  exact ⟨by linarith only [hl,hη],by linarith only [hu,hη]⟩

theorem closest (hLU : L < U) :
    ∃ C ≥ (1:ℝ), ∃ δ > (0:ℝ), ∀ y ∈ ball a δ, ∀ r ∈ Ioc (0:ℝ) δ, ∀ u ∈ Icc L U,
      ∃ b ∈ p.angular, |u-b (y,r)|^m ≤ C*|f ((y,r),u)| ∧
        |f ((y,r),b (y,r))| ≤ C*|f ((y,r),u)| ∧
        ∀ c ∈ p.angular, |u-b (y,r)| ≤ |u-c (y,r)| := by
  obtain ⟨C,hC,δ,hδ,he⟩ := p.estimates
  obtain ⟨ε,hε,hi⟩ := p.angular_inside hLU
  have ht : C ≤ C*2^m := le_mul_of_one_le_right (zero_le_one.trans hC)
    (one_le_pow₀ one_le_two)
  refine ⟨C*2^m,hC.trans ht,min δ ε,lt_min hδ hε,?_⟩
  intro y hy r hr u hu
  have hy' := ball_subset_ball (min_le_left δ ε) hy
  obtain ⟨⟨c,hc,hd⟩,hw⟩ := he y hy' r (Ioc_subset_Ioc_right (min_le_left δ ε) hr) u hu
  obtain ⟨b,hb,hm⟩ := p.angular.exists_min_image (fun b => |u-b (y,r)|) ⟨_,p.angular_left⟩
  refine ⟨b,hb,?_,?_,hm⟩
  · exact (pow_le_pow_left₀ (abs_nonneg _) (hm c (p.angular_mem hc)) m).trans
      (hd.trans (mul_le_mul_of_nonneg_right ht (abs_nonneg _)))
  refine hw y hy' r ⟨hr.1,le_rfl⟩ (b (y,r))
    (hi y (ball_subset_ball (min_le_right δ ε) hy) r
      (Ioc_subset_Ioc_right (min_le_right δ ε) hr) b hb) 2 one_le_two ?_
  intro j hj
  apply (abs_sub_le _ u _).trans
  rw [abs_sub_comm (b (y,r)) u,two_mul]
  exact add_le_add_left (hm _ (p.angular_mem hj)) _

end Pattern
end UniqueCFT.Rigidity.Newton
end
