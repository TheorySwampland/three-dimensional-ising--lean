module

public import UniqueCFT.Observation.Collision.Cost
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dyadic summation for the seven collision cases

A branch carries precisely the scale indices used in its bound. The
finite cutoff can be chosen after fixing the separation threshold.
Unused labels contribute the unrestricted one-window factor.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Collision

/-- The seven estimates after cancellation of the isolated pair. -/
inductive Branch (N : ℕ) where
  | single
  | cancellation (i : Fin N)
  | pair (i : Fin N)
  | crowdedPair (i j : Fin N)
  | crowdedSingle (i : Fin N)
  | triple (i j : Fin N)
  | crowdedTriple (i j k : Fin N)

namespace Branch

variable {N : ℕ}

abbrev Code (N : ℕ) := Unit ⊕ Fin N ⊕ Fin N ⊕ (Fin N × Fin N) ⊕
    Fin N ⊕ (Fin N × Fin N) ⊕ (Fin N × Fin N × Fin N)

def indexEquiv (N : ℕ) : Code N ≃ Branch N where
  toFun := Sum.elim (fun _ => single) (Sum.elim cancellation (Sum.elim pair
    (Sum.elim (fun ij => crowdedPair ij.1 ij.2) (Sum.elim crowdedSingle
      (Sum.elim (fun ij => triple ij.1 ij.2) (fun ijk => crowdedTriple ijk.1 ijk.2.1 ijk.2.2))))))
  invFun
    | single => .inl ()
    | cancellation i => .inr (.inl i)
    | pair i => .inr (.inr (.inl i))
    | crowdedPair i j => .inr (.inr (.inr (.inl (i, j))))
    | crowdedSingle i => .inr (.inr (.inr (.inr (.inl i))))
    | triple i j => .inr (.inr (.inr (.inr (.inr (.inl (i, j))))))
    | crowdedTriple i j k => .inr (.inr (.inr (.inr (.inr (.inr (i, j, k))))))
  left_inv := by rintro (_ | _ | _ | _ | _ | _ | _) <;> rfl
  right_inv := by intro b; cases b <;> rfl

instance : Fintype (Branch N) := Fintype.ofEquiv _ (indexEquiv N)

/-- Labels removed or constrained to a smaller window. -/
def arity : Branch N → ℕ
  | single => 1
  | cancellation _ | pair _ => 2
  | triple _ _ => 3
  | crowdedPair _ _ | crowdedSingle _ | crowdedTriple _ _ _ => 4

theorem sum_eq (f : Branch N → ℝ) :
    ∑ b, f b = f single + ((∑ i, f (cancellation i)) + ((∑ i, f (pair i)) +
      ((∑ i, ∑ j, f (crowdedPair i j)) + ((∑ i, f (crowdedSingle i)) +
      ((∑ i, ∑ j, f (triple i j)) + (∑ i, ∑ j, ∑ k, f (crowdedTriple i j k))))))) := by
  rw [← Equiv.sum_comp (indexEquiv N)]
  simp [indexEquiv, Fintype.sum_sum_type, Fintype.sum_prod_type]

end Branch

namespace Regime

variable (s : Regime) {N : ℕ}

/-- Cost before inserting the remaining labels. -/
def localCost : Branch N → ℝ
  | .single => s.single
  | .cancellation i => s.cancellation i
  | .pair i => s.pair i
  | .crowdedPair i j => s.crowdedPair i j
  | .crowdedSingle i => s.crowdedSingle i
  | .triple i j => s.triple i j
  | .crowdedTriple i j k => s.crowdedTriple i j k

/-- Geometric factor after extracting the target power of the outer width. -/
def weight : Branch N → ℝ
  | .single => 1
  | .cancellation i => decay (beta s.γ) i
  | .pair i => decay (1 / 2) i
  | .crowdedPair i j => decay (1 / 2) i * decay (2 * beta s.γ) j
  | .crowdedSingle i => decay (1 / 2 + 2 * beta s.γ) i
  | .triple i j => decay (1 / 2) i * decay (beta s.γ) j
  | .crowdedTriple i j k => decay (1 / 2) i * decay (beta s.γ) j * decay (beta s.γ) k

theorem weight_nonneg (b : Branch N) : 0 ≤ s.weight b := by
  cases b <;> simp only [weight, decay] <;> positivity

theorem localCost_le (b : Branch N) :
    s.localCost b ≤ s.target b.arity * s.weight b := by
  cases b with
  | cancellation i =>
    simp only [localCost, cancellation_eq, weight, Branch.arity]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (s.target_pos _).le s.small)
      (decay_nonneg _ _)
  | _ =>
    simp only [localCost, weight, Branch.arity, single_eq, pair_eq, crowdedPair_eq,
      crowdedSingle_eq, triple_eq, crowdedTriple_eq, mul_one, mul_assoc, le_refl]

/-- Constant for the sum over all possible dyadic scales. -/
def totalWeight : ℝ :=
  1 + (series (beta s.γ) + (series (1 / 2) +
    (series (1 / 2) * series (2 * beta s.γ) + (series (1 / 2 + 2 * beta s.γ) +
    (series (1 / 2) * series (beta s.γ) +
      series (1 / 2) * series (beta s.γ) * series (beta s.γ))))))

theorem one_le_totalWeight : 1 ≤ s.totalWeight := by
  have h₁ := series_pos s.beta_pos
  have h₂ := series_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  have h₃ := series_pos (show 0 < 2 * beta s.γ by linarith [s.beta_pos])
  have h₄ := series_pos (show 0 < 1 / 2 + 2 * beta s.γ by linarith [s.beta_pos])
  unfold totalWeight
  exact le_add_of_nonneg_right (by positivity)

theorem sum_weight_le (N : ℕ) : (∑ b : Branch N, s.weight b) ≤ s.totalWeight := by
  rw [Branch.sum_eq]
  simp only [weight, ← Finset.mul_sum, ← Finset.sum_mul, totalWeight]
  have hsum (p : ℝ) : 0 ≤ ∑ i : Fin N, decay p i :=
    Finset.sum_nonneg fun _ _ => decay_nonneg _ _
  have h₁ := series_pos s.beta_pos
  have h₂ := series_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  have h₃ := series_pos (show 0 < 2 * beta s.γ by linarith [s.beta_pos])
  gcongr <;> first | exact hsum _ | (apply sum_decay_le; linarith [s.beta_pos])

/-- All unused labels pay the outer width. For a branch that requires
too many labels there is no contribution. -/
def cost (n : ℕ) (b : Branch N) : ℝ :=
  if b.arity ≤ n then s.localCost b * s.residual (n - b.arity) else 0

theorem cost_le (n : ℕ) (b : Branch N) : s.cost n b ≤ s.target n * s.weight b := by
  unfold cost
  split
  next h =>
    refine (mul_le_mul_of_nonneg_right (s.localCost_le b) (s.residual_pos _).le).trans_eq ?_
    rw [mul_right_comm, target_mul_residual, Nat.add_sub_of_le h]
  next => exact mul_nonneg (s.target_pos _).le (s.weight_nonneg _)

theorem sum_cost_le (n N : ℕ) : (∑ b : Branch N, s.cost n b) ≤ s.target n * s.totalWeight := by
  refine (Finset.sum_le_sum (fun b _ => s.cost_le n b)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (s.sum_weight_le N) (s.target_pos n).le

end Regime
end UniqueCFT.Observation.Collision
end
