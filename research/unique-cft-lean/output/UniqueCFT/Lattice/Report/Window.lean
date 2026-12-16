module

public import UniqueCFT.Lattice.Report.Influence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed finite vector of weighted windows of a bounded fine mark.
The response can depend on the coarse cell. A uniform positive floor
and an ordinary probability Lipschitz bound suffice for all records. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Real

variable {A B I O P : Type*} [Fintype B] {π : I → O}

/-- Finite-dimensional output rule with independent sampling in each
coarse cell. The scale parameter is supplied separately. -/
structure Window (π : I → O) (A B P : Type*) [Fintype B] where
  mark : A → ℝ
  bounded : ∀ a, |mark a| ≤ 1
  weight : O → P → I → ℝ
  support : ∀ k u i, π i ≠ k → weight k u i = 0
  response : O → (P → ℝ) → Law B

/-- A log-ratio estimate from a lower probability and an absolute error. -/
theorem log_gap_of_floor {p q m d : ℝ} (hp : 0 < p) (hm : 0 < m) (hq : m ≤ q)
    (hd : |p - q| ≤ d) : log p - log q ≤ d / m := by
  have hq' := hm.trans_le hq
  rw [← log_div hp.ne' hq'.ne']
  apply (log_le_sub_one_of_pos (div_pos hp hq')).trans
  rw [← div_self hq'.ne', ← sub_div]
  exact div_le_div₀ ((abs_nonneg _).trans hd) ((le_abs_self _).trans hd) hm hq

namespace Window

variable (W : Window π A B P)

/-- Uniform parameters at a chosen family of output windows. -/
structure Regular (W : Window π A B P) (M L m : ℝ) : Prop where
  positive : 0 < m
  nonneg : 0 ≤ L
  maximum : 0 ≤ M
  size : ∀ k u i, |W.weight k u i| ≤ M
  floor : ∀ k x y, m ≤ (W.response k x).mass y
  lipschitz : ∀ k x x' y δ, 0 ≤ δ → (∀ u, |x u - x' u| ≤ δ) →
    |(W.response k x).mass y - (W.response k x').mass y| ≤ L * δ

variable [Fintype I]

/-- For width b the scale parameter s will be λ / b³. -/
def input (s : ℝ) (k : O) (x : I → A) (u : P) : ℝ :=
  s * ∑ i, W.weight k u i * W.mark (x i)

def rule (s : ℝ) : BlockRule π A B where
  law k x := W.response k (W.input s k x)
  respects k x y h := by
    apply congrArg (W.response k)
    funext u
    unfold input
    apply congrArg (s * ·)
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : π i = k
    · rw [h i hi]
    · rw [W.support k u i hi, zero_mul, zero_mul]

variable {W} {M L m : ℝ}

theorem Regular.input_change (h : W.Regular M L m) (s : ℝ) (k : O) (u : P)
    (i : I) (x y : I → A) (hxy : ∀ j, j ≠ i → x j = y j) :
    |W.input s k x u - W.input s k y u| ≤ |s| * (M * 2) := by
  unfold input
  rw [← mul_sub, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun j _ hj => by rw [hxy _ hj, sub_self]), ← mul_sub, abs_mul, abs_mul]
  have hmark : |W.mark (x i) - W.mark (y i)| ≤ 2 :=
    (abs_sub _ _).trans (by linarith only [W.bounded (x i), W.bounded (y i)])
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (h.size _ _ _) hmark (abs_nonneg _) h.maximum) (abs_nonneg _)

/-- The coefficient is independent of the number of reported blocks. -/
theorem Regular.influence [Fintype O] [DecidableEq O] (h : W.Regular M L m) (s : ℝ) :
    Influence (W.rule s).joint (fun _ => L * (|s| * (M * 2)) / m) := by
  apply BlockRule.influence
  intro i x y hxy b
  have hbound := h.maximum
  exact log_gap_of_floor ((W.response _ _).positive _) h.positive (h.floor _ _ _)
    (h.lipschitz (π i) (W.input s (π i) x) (W.input s (π i) y) b _ (by positivity)
      (fun u => h.input_change s _ u i x y hxy))

/-- With the physical weight λ / b³ the cost of changing a protected
region of J fine letters is proportional to its relative volume. -/
theorem Regular.oscillation [DecidableEq I] [Fintype O] [DecidableEq O]
    (h : W.Regular M L m) (J : Finset I) (b : ℕ) (gain : ℝ) (y : O → B) :
    LogOscillation J (fun x => ((W.rule (gain / (b : ℝ) ^ 3)).joint x).mass y)
      (J.card * (L * (|gain / (b : ℝ) ^ 3| * (M * 2)) / m)) :=
  (h.influence _).constant J y

end Window
end UniqueCFT.Report
end
