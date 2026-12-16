module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Summing a power-decaying increment on every doubling interval gives
one constant and an error of the same order at all real radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Quadrature

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

theorem limit_of_double {F : ℝ → E} {s M p : ℝ} (hs : 0 < s) (hM : 0 ≤ M)
    (hp : 0 < p) (hf : ∀ x y, s ≤ x → x ≤ y → y ≤ 2*x → ‖F y - F x‖ ≤ M*x^(-p)) :
    ∃ c : E, ∃ K : ℝ, 0 ≤ K ∧ ∀ x, s ≤ x → ‖F x - c‖ ≤ K*x^(-p) := by
  let a := (2:ℝ)^(-p)
  have ha : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hp)
  have ha' : 0 ≤ a := Real.rpow_nonneg (by norm_num) _
  let K := M/(1-a)
  have hK : 0 ≤ K := div_nonneg hM (sub_nonneg.mpr ha.le)
  have he : K*a+M = K := by
    have hm : K*(1-a) = M := div_mul_cancel₀ _ (sub_ne_zero.mpr ha.ne')
    linarith only [hm]
  have hMK : M ≤ K := by linarith only [he,mul_nonneg hK ha']
  have hd (n : ℕ) : ∀ x y, s ≤ x → x ≤ y → y ≤ 2^n*x → dist (F y) (F x) ≤ K*x^(-p) := by
    induction n with
    | zero =>
      intro x y hx hxy hy
      rw [pow_zero,one_mul] at hy
      rw [le_antisymm hy hxy,dist_self]
      exact mul_nonneg hK (Real.rpow_nonneg (hs.le.trans hx) _)
    | succ n ih =>
      intro x y hx hxy hy
      have hx' := hs.trans_le hx
      by_cases ht : y ≤ 2*x
      · rw [dist_eq_norm]
        exact (hf x y hx hxy ht).trans (mul_le_mul_of_nonneg_right hMK
          (Real.rpow_nonneg hx'.le _))
      rw [pow_succ,mul_assoc] at hy
      have hv := ih (2*x) y (by linarith only [hx,hx']) (le_of_not_ge ht) hy
      refine (dist_triangle _ (F (2*x)) _).trans ((add_le_add (d := M*x^(-p)) hv ?_).trans_eq ?_)
      · rw [dist_eq_norm]
        exact hf x (2*x) hx (by linarith only [hx']) le_rfl
      · rw [Real.mul_rpow (by norm_num) hx'.le,← mul_assoc,← add_mul,he]
  have ht (x y : ℝ) (hx : s ≤ x) (hy : x ≤ y) : dist (F y) (F x) ≤ K*x^(-p) := by
    have hpx := hs.trans_le hx
    obtain ⟨n,_,hn⟩ := exists_nat_pow_near ((one_le_div hpx).mpr hy) (by norm_num : (1:ℝ)<2)
    exact hd (n+1) x y hx hy ((div_lt_iff₀ hpx).mp hn).le
  have hc : CauchySeq F := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    have h₀ : Tendsto (fun x : ℝ => K*x^(-p)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop hp).const_mul K
    obtain ⟨x,hx,hx'⟩ := ((eventually_ge_atTop s).and (h₀.eventually (gt_mem_nhds hε))).exists
    exact ⟨x,fun y hy => (ht x y hx hy).trans_lt hx'⟩
  obtain ⟨c,hc'⟩ := cauchy_map_iff_exists_tendsto.mp hc
  refine ⟨c,K,hK,fun x hx => ?_⟩
  rw [← dist_eq_norm,dist_comm]
  exact le_of_tendsto (hc'.dist tendsto_const_nhds)
    ((eventually_ge_atTop x).mono fun y hy => ht x y hx hy)

end UniqueCFT.Rigidity.Quadrature
end
