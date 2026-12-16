module

public import UniqueCFT.Lattice.ExternalField.Ghost
public import IsingI.Shell.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A free sign in an arbitrary magnetic background

Splitting off its two values is exact for a directed interaction. In
zero background, the correlation with the free sign is magnetization
in the corresponding positive field.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion.Sign

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open Mixing.Ghost
open scoped Classical

variable {V : Type*}

def attach : (Bool × (V → Bool)) ≃ (Option V → Bool) where
  toFun z := fun i => Option.elim i z.1 z.2
  invFun τ := (τ none, fun i => τ (some i))
  left_inv _ := rfl
  right_inv τ := by funext i; cases i <;> rfl

private theorem attach_none (σ : V → Bool) (b : Bool) : attach (b,σ) none = b := rfl
private theorem attach_some (σ : V → Bool) (b : Bool) (i : V) :
    attach (b,σ) (some i) = σ i := rfl

variable [Fintype V] (J : V → V → ℝ) (h k : V → ℝ)

theorem energy_join (σ : Option V → Bool) :
    hamiltonian (join J k) (field h 0) σ =
      (∑ u, ∑ v, J u v * sgn (σ (some u)) * sgn (σ (some v))) +
      ∑ u, (h u * sgn (σ (some u)) + k u * sgn (σ (some u)) * sgn (σ none)) := by
  simp only [hamiltonian, Fintype.sum_option, join, field, zero_mul, Finset.sum_const_zero,
    Finset.sum_add_distrib]
  ring

private theorem mass_true (σ : V → Bool) :
    mass (join J k) (field h 0) (attach (true,σ)) = mass J (h+k) σ := by
  rw [mass, energy_join, mass]
  simp only [attach_none, attach_some, show sgn true = 1 from rfl, mul_one,
    hamiltonian, Pi.add_apply, add_mul]

private theorem mass_false (σ : V → Bool) :
    mass (join J k) (field h 0) (attach (false,σ)) = mass J (h-k) σ := by
  rw [mass, energy_join, mass]
  simp only [attach_none, attach_some, show sgn false = -1 from rfl,
    mul_neg_one, hamiltonian, Pi.sub_apply, sub_eq_add_neg, add_mul, neg_mul]

local instance optionDec : DecidableEq (Option V) := fun x y => Classical.propDecidable (x = y)

theorem sum_split (F : (Option V → Bool) → ℝ) :
    (∑ σ, mass (join J k) (field h 0) σ * F σ) =
      (∑ σ, mass J (h+k) σ * F (attach (true,σ))) +
      ∑ σ, mass J (h-k) σ * F (attach (false,σ)) := by
  rw [← attach.sum_comp]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, mass_true, mass_false]

def mixture (a b : ℝ) :=
  (a * part J (h+k) + b * part J (h-k)) / (part J (h+k) + part J (h-k))

theorem mixture_le {a b c : ℝ} (ha : a ≤ c) (hb : b ≤ c) :
    mixture J h k a b ≤ c := by
  rw [mixture, div_le_iff₀ (add_pos (part_pos _ _) (part_pos _ _)), mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right ha (part_pos _ _).le)
    (mul_le_mul_of_nonneg_right hb (part_pos _ _).le)

theorem average_split (F : (Option V → Bool) → ℝ) :
    average (join J k) (field h 0) F =
      mixture J h k (average J (h+k) (fun σ => F (attach (true,σ))))
        (average J (h-k) (fun σ => F (attach (false,σ)))) := by
  have hp := sum_split J h k (fun _ => 1)
  simp only [mul_one] at hp
  change part (join J k) (field h 0) = part J (h+k) + part J (h-k) at hp
  rw [mixture, average_mul_part, average_mul_part, average, hp, sum_split]

theorem mean_split (i : V) :
    mean (join J k) (field h 0) (some i) =
      mixture J h k (mean J (h+k) i) (mean J (h-k) i) :=
  average_split J h k _

theorem cross_split (i : V) :
    correlation (join J k) (field h 0) (some i) none =
      mixture J h k (mean J (h+k) i) (-mean J (h-k) i) := by
  rw [correlation, average_split]
  have he (σ : V → Bool) (b : Bool) : attach (b,σ) (some i) = σ i := rfl
  have hf (σ : V → Bool) (b : Bool) : attach (b,σ) none = b := rfl
  simp only [he, hf, show sgn true = 1 from rfl, show sgn false = -1 from rfl, mul_one,
    average, mean, mul_neg, Finset.sum_neg_distrib, neg_div]

theorem pair_split (i j : V) :
    correlation (join J k) (field h 0) (some i) (some j) =
      mixture J h k (correlation J (h+k) i j) (correlation J (h-k) i j) :=
  average_split J h k _

theorem correlation_comm {W : Type*} [Fintype W] (K : W → W → ℝ) (f : W → ℝ) (i j : W) :
    correlation K f i j = correlation K f j i := by
  exact congrArg (average K f) (funext fun σ => mul_comm (sgn (σ i)) (sgn (σ j)))

omit [Fintype V] in
theorem field_zero : field (fun _ : V => 0) 0 = 0 := by
  funext i
  cases i <;> rfl

theorem cross_zero (i : V) :
    correlation (join J k) 0 (some i) none = mean J k i := by
  have hz : field (0 : V → ℝ) 0 = 0 := field_zero
  rw [← hz, cross_split, zero_add, zero_sub, mean_neg, neg_neg, mixture, ← mul_add,
    mul_div_cancel_right₀ _ (add_pos (part_pos _ _) (part_pos _ _)).ne']

theorem zero_join_pair (i j : V) : correlation (join J 0) 0 (some i) (some j) =
    correlation J 0 i j := by
  have hz : field (0 : V → ℝ) 0 = 0 := field_zero
  rw [← hz, pair_split, add_zero, sub_zero, mixture, ← mul_add,
    mul_div_cancel_right₀ _ (add_pos (part_pos _ _) (part_pos _ _)).ne']

end UniqueCFT.Fusion.Sign
end
