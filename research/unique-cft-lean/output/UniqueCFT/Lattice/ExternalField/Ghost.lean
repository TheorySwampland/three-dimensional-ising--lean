module

public import NonGaussianQFT.Deletion.DSSInfluence
public import UniqueCFT.Lattice.ExternalField.Bias
import Mathlib.Tactic.Ring

/-!
An auxiliary sign at `none` turns one of the two external fields into
ferromagnetic edges. The two partition weights are its two marginal masses.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing.Ghost

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open scoped Classical

variable {V : Type*}

/-- Couple each ordinary site to one auxiliary spin by a directed edge. -/
def join (J : V → V → ℝ) (k : V → ℝ) : Option V → Option V → ℝ
  | some i, some j => J i j
  | some i, none => k i
  | none, _ => 0

theorem join_nonneg {J : V → V → ℝ} {k : V → ℝ} (hJ : ∀ i j, 0 ≤ J i j) (hk : 0 ≤ k) :
    ∀ i j, 0 ≤ join J k i j := by
  rintro (_ | i) j
  · exact le_rfl
  · cases j with
    | none => exact hk i
    | some j => exact hJ i j

/-- Ordinary field together with an independently adjustable auxiliary field. -/
def field (g : V → ℝ) (t : ℝ) : Option V → ℝ
  | some i => g i
  | none => t

private def spins (a : Bool) (σ : V → Bool) : Option V → Bool
  | some i => σ i
  | none => a

private def splitEquiv : (Bool × (V → Bool)) ≃ (Option V → Bool) where
  toFun z := spins z.1 z.2
  invFun τ := (τ none, fun i => τ (some i))
  left_inv _ := rfl
  right_inv τ := by funext i; cases i <;> rfl

variable [Fintype V]

private theorem weight_pos (J : V → V → ℝ) (k g : V → ℝ) (t : ℝ) (σ : V → Bool) :
    mass (join J k) (field g t) (spins true σ) = Real.exp t * mass J (g + k) σ := by
  rw [mass, mass, ← Real.exp_add]
  apply congrArg Real.exp
  simp only [hamiltonian, Fintype.sum_option, spins, join, field, zero_mul,
    Finset.sum_const_zero, Pi.add_apply, add_mul, Finset.sum_add_distrib,
    show sgn true = 1 from rfl, mul_one]
  ring

private theorem weight_neg (J : V → V → ℝ) (k g : V → ℝ) (t : ℝ) (σ : V → Bool) :
    mass (join J k) (field g t) (spins false σ) = Real.exp (-t) * mass J (g - k) σ := by
  rw [mass, mass, ← Real.exp_add]
  apply congrArg Real.exp
  simp only [hamiltonian, Fintype.sum_option, spins, join, field, zero_mul, neg_zero,
    Finset.sum_const_zero, Pi.sub_apply, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, show sgn false = -1 from rfl, mul_neg_one, Finset.sum_neg_distrib]
  ring

/-- The auxiliary spin records the odds of the two signs of the field `k`. -/
theorem mean_eq_bias (J : V → V → ℝ) (k g : V → ℝ) (t : ℝ) :
    mean (join J k) (field g t) none =
      bias (Real.exp t * part J (g + k)) (Real.exp (-t) * part J (g - k)) := by
  have hs (a : Bool) (σ : V → Bool) : splitEquiv (a, σ) = spins a σ := rfl
  let : DecidableEq (Option V) := fun a b => Classical.propDecidable (a = b)
  rw [mean, average, part, ← splitEquiv.sum_comp, ← splitEquiv.sum_comp]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, hs, weight_pos, weight_neg,
    show ∀ σ : V → Bool, sgn (spins true σ none) = 1 from fun _ => rfl,
    show ∀ σ : V → Bool, sgn (spins false σ none) = -1 from fun _ => rfl,
    mul_neg_one, mul_one, Finset.sum_neg_distrib, ← Finset.mul_sum, bias, part]
  ring

end UniqueCFT.Mixing.Ghost
end
