module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Product estimates for pure derivatives with a common length
scale. The prefactor of the second jet is independent of its order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Quadrature

open scoped ContDiff

def productCost (B D : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) * (|B i| * |D (p-i)|)

theorem productCost_nonneg (B D : ℕ → ℝ) (p : ℕ) : 0 ≤ productCost B D p :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem product_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : ℝ → ℝ} {f : ℝ → V} {B D : ℕ → ℝ} {ε M : ℝ}
    (he : 0 < ε) (hM : 0 ≤ M)
    (hg : ContDiffAt ℝ ∞ g 0) (hf : ContDiffAt ℝ ∞ f 0)
    (h₁ : ∀ i : ℕ, ‖iteratedDeriv i g 0‖ ≤ B i / ε^i)
    (h₂ : ∀ i : ℕ, ‖iteratedDeriv i f 0‖ ≤ D i * M / ε^i)
    (p : ℕ) :
    ‖iteratedDeriv p (fun t => g t • f t) 0‖ ≤ productCost B D p * M / ε^p := by
  have h := iteratedDerivWithin_smul (n := p) (Set.mem_univ 0) uniqueDiffOn_univ
    (hg.of_le (by simp) |>.contDiffWithinAt) (hf.of_le (by simp) |>.contDiffWithinAt)
  simp only [iteratedDerivWithin_univ] at h
  change ‖iteratedDeriv p (g • f) 0‖ ≤ _
  rw [h,productCost,Finset.sum_mul,div_eq_mul_inv,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have h₁' := (h₁ i).trans (div_le_div_of_nonneg_right (le_abs_self _) (pow_nonneg he.le _))
  have h₂' := (h₂ (p-i)).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self _) hM) (pow_nonneg he.le _))
  refine norm_nsmul_le.trans ?_
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h₁' h₂' (norm_nonneg _)
    (by positivity)) (by positivity : 0 ≤ (p.choose i : ℝ))).trans_eq ?_
  rw [div_mul_div_comm,←pow_add,Nat.add_sub_of_le hi']
  ring

end UniqueCFT.Rigidity.Quadrature
end
