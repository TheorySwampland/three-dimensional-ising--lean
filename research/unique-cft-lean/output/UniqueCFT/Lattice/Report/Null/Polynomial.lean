module

public import UniqueCFT.Lattice.Report.ReverseDecay
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On the scale of a growing input support the trivial oscillation
bound suffices. At larger distances the common exponential estimate
absorbs every polynomial weight, independently of the support. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open Filter QFTModel.Ising3D
open scoped Topology

def extent (j : ℕ) : ℕ := 10*(j+1)

theorem far_budget (p : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 4*(k+6) ≤ m →
      (1+(m:ℝ))^p * Reach.budget k (box m) (box m) ≤ 1 := by
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one p
    (by norm_num : 0 ≤ (15/16:ℝ)) (by norm_num)).const_mul ((2:ℝ)^p * 216)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const zero_lt_one,Reach.variable_geometric,
    eventually_ge_atTop 1] with m hm hv hm' k hk
  have hp : (1:ℝ) ≤ m := by exact_mod_cast hm'
  have he : (2:ℝ)^(k+6) ≤ (5/4:ℝ)^m := by
    calc
      _ ≤ ((5/4:ℝ)^4)^(k+6) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) hk
  have hx : Reach.budget k (box m) (box m) ≤ 216 * (15/16:ℝ)^m := by
    refine (hv k (by omega)).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 216)) (by positivity)).trans_eq ?_)
    rw [mul_assoc,← mul_pow]
    norm_num
  have hy := pow_le_pow_left₀ (by positivity : 0 ≤ 1+(m:ℝ)) (by linarith : 1+(m:ℝ) ≤ 2*m) p
  refine (mul_le_mul hy hx (Reach.budget_nonneg _ _ _) (by positivity)).trans
    (le_trans (le_of_eq ?_) hm)
  rw [mul_pow]
  ring

theorem budget_polynomial (p : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j m : ℕ,
      (1+(m:ℝ))^p * min 2 (Reach.budget (extent j + 1) (box m) (box m)) ≤
        C * (1+(j:ℝ))^p := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (far_budget p)
  let L : ℝ := 70+M
  let C := max 1 (L^p * 2)
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C,hC,fun j m => ?_⟩
  by_cases hm : M ≤ m ∧ 4*(extent j + 1 + 6) ≤ m
  · apply (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans
    exact (hM m hm.1 _ hm.2).trans (one_le_mul_of_one_le_of_one_le hC
      (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))
  have hh : 1 + (m:ℝ) ≤ L * (1 + j) := by
    have ht : 1+m ≤ 70*(1+j)+M := by unfold extent at hm; omega
    have hu : 1 + (m:ℝ) ≤ 70 * (1 + j) + M := by exact_mod_cast ht
    unfold L
    linarith only [hu,mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (Nat.cast_nonneg (α := ℝ) j)]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hh p) (min_le_left _ _)
    (le_min (by norm_num) (Reach.budget_nonneg _ _ _)) (by unfold L; positivity)).trans ?_
  rw [mul_pow,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end UniqueCFT.Report.Null
end
