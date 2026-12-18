module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovering one coefficient from successive approximations

The leading channel retains at least a factor α per step. After adjusting
its coefficient the residual contracts by β < α. Restarting the geometric
series at each step controls the tail *in the norm at that step*, so an
upper power law for the leading channel is unnecessary.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem coefficient_distance (x y : E) (c d : ℝ) :
    |c - d| * ‖y‖ ≤ ‖x - c • y‖ + ‖x - d • y‖ := by
  rw [← Real.norm_eq_abs, ← norm_smul, sub_smul]
  rw [show c • y - d • y = (x - d • y) - (x - c • y) by abel]
  exact (norm_sub_le _ _).trans_eq (add_comm _ _)

theorem adjust_residual (x y : E) (c d : ℝ) :
    ‖x - d • y‖ ≤ ‖x - c • y‖ + |c - d| * ‖y‖ := by
  rw [← Real.norm_eq_abs, ← norm_smul, sub_smul]
  exact (show ‖x - d • y‖ = ‖x - c • y + (c • y - d • y)‖ by
    rw [sub_add_sub_cancel]).trans_le (norm_add_le _ _)

variable {α β : ℝ}

/-- The constant multiplying the initial error in the coefficient bound. -/
def tailFactor (α β : ℝ) : ℝ := (1 + β) / (α - β)

theorem tailFactor_pos (hb : 0 ≤ β) (hba : β < α) : 0 < tailFactor α β :=
  div_pos (by linarith) (sub_pos.mpr hba)

private theorem weighted_limit (a u : ℕ → ℝ) (E₀ : ℝ)
    (hb : 0 ≤ β) (hba : β < α) (ha : 0 < a 0)
    (hret : ∀ n, α * a n ≤ a (n + 1))
    (hd : ∀ n, |u n - u (n + 1)| * a (n + 1) ≤ (1 + β) * β ^ n * E₀) :
    ∃ c : ℝ, ∀ n, |u n - c| * a n ≤ tailFactor α β * β ^ n * E₀ := by
  have ha' : 0 < α := hb.trans_lt hba
  have hpos (n : ℕ) : 0 < a n := by
    induction n with
    | zero => exact ha
    | succ n ih => exact (mul_pos ha' ih).trans_le (hret n)
  have hratio : β / α < 1 := (div_lt_one ha').mpr hba
  have hloop (n k : ℕ) : α ^ k * a n ≤ a (n + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih ha'.le).trans (hret (n + k))
  let C (n : ℕ) := (1 + β) * β ^ n * E₀ / (α * a n)
  have hgeom (n k : ℕ) :
      dist (u (n + k)) (u (n + (k + 1))) ≤ C n * (β / α) ^ k := by
    have hp : 0 < α ^ (k + 1) * a n := mul_pos (pow_pos ha' _) (hpos n)
    rw [Real.dist_eq]
    apply (mul_le_mul_iff_left₀ hp).mp
    calc
      _ ≤ |u (n+k) - u (n+k+1)| * a (n+k+1) :=
        mul_le_mul_of_nonneg_left (hloop n (k+1)) (abs_nonneg _)
      _ ≤ (1 + β) * β ^ (n + k) * E₀ := hd (n + k)
      _ = _ := by
        dsimp only [C]
        rw [div_pow, pow_add, pow_succ]
        have hn := (hpos n).ne'
        field_simp
  have hc : CauchySeq u :=
    cauchySeq_of_le_geometric (β / α) (C 0) hratio (by simpa only [zero_add] using hgeom 0)
  obtain ⟨c, ht⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨c, fun n => ?_⟩
  have hs : Tendsto (fun k => u (n + k)) atTop (𝓝 c) := by
    simpa only [Nat.add_comm n] using (tendsto_add_atTop_iff_nat n).mpr ht
  have htail := dist_le_of_le_geometric_of_tendsto₀ (β / α) (C n) hratio (hgeom n) hs
  rw [Nat.add_zero, Real.dist_eq] at htail
  refine (mul_le_mul_of_nonneg_right htail (hpos n).le).trans_eq ?_
  have hn := (hpos n).ne'
  have hp := (sub_pos.mpr hba).ne'
  dsimp only [C, tailFactor]
  rw [one_sub_div ha'.ne']
  field_simp

/-- If each scale can be fitted from the previous one, a single scalar
works simultaneously at every scale, with no accumulated loss of exponent. -/
theorem fixed_discrete (x y : ℕ → E) (hb : 0 ≤ β) (hba : β < α)
    (hy : 0 < ‖y 0‖)
    (hret : ∀ n, α * ‖y n‖ ≤ ‖y (n + 1)‖)
    (hmono : ∀ (n : ℕ) (c : ℝ), ‖x (n + 1) - c • y (n + 1)‖ ≤ ‖x n - c • y n‖)
    (hfit : ∀ (n : ℕ) (c : ℝ), ∃ d : ℝ,
      ‖x (n + 1) - d • y (n + 1)‖ ≤ β * ‖x n - c • y n‖) :
    ∃ c : ℝ, |c| * ‖y 0‖ ≤ tailFactor α β * ‖x 0‖ ∧
      ∀ n, ‖x n - c • y n‖ ≤ (1 + tailFactor α β) * β ^ n * ‖x 0‖ := by
  choose nextFit hnext using hfit
  let u : ℕ → ℝ := Nat.rec 0 (fun n c => nextFit n c)
  have hstep (n : ℕ) :
      ‖x (n + 1) - u (n + 1) • y (n + 1)‖ ≤ β * ‖x n - u n • y n‖ := hnext n (u n)
  have he (n : ℕ) : ‖x n - u n • y n‖ ≤ β ^ n * ‖x 0‖ := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact (hstep n).trans (mul_le_mul_of_nonneg_left ih hb)
  have hd (n : ℕ) :
      |u n - u (n + 1)| * ‖y (n + 1)‖ ≤ (1 + β) * β ^ n * ‖x 0‖ := by
    refine (coefficient_distance (x (n + 1)) _ _ _).trans ?_
    refine (add_le_add ((hmono n (u n)).trans (he n)) (he (n + 1))).trans_eq ?_
    rw [pow_succ]
    ring
  obtain ⟨c, hc⟩ := weighted_limit (fun n => ‖y n‖) u ‖x 0‖ hb hba hy hret hd
  refine ⟨c, by simpa [u] using hc 0, fun n => ?_⟩
  exact (adjust_residual (x n) (y n) (u n) c).trans
    ((add_le_add (he n) (hc n)).trans_eq (by ring))

end StressTensor.Mirror
end
