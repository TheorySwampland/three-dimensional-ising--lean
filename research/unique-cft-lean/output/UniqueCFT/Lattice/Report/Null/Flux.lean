module

public import UniqueCFT.Lattice.Report.Gauge.Screen
public import UniqueCFT.Lattice.Report.ReachDecay
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Changing all letters of an inner cube costs its cardinality
times the one-letter estimate. The resulting loss still tends to zero
faster than any prescribed power of the radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open Filter QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (box_card_cast)
open scoped Classical Topology

theorem letter_sum {I A : Type} {s : Finset I} {F : (I → A) → ℝ} {C : ℝ}
    (h : ∀ j ∈ s, ∀ x y : I → A, (∀ l, l ≠ j → x l = y l) → |F x - F y| ≤ C)
    (x y : I → A) (he : ∀ l ∉ s, x l = y l) :
    |F x-F y| ≤ (s.card:ℝ)*C := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    rw [show x = y from funext fun l => he _ (Finset.notMem_empty l)]
    simp
  | @insert i s hi ih =>
    let z := Function.update x i (y i)
    have hx := h i (Finset.mem_insert_self _ _) x z
      (fun l hl => (Function.update_of_ne hl _ _).symm)
    have hy := ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) z (by
      intro l hl
      by_cases he' : l = i
      · subst l
        exact Function.update_self _ _ _
      exact (Function.update_of_ne he' _ _).trans
        (he _ (fun h => hl ((Finset.mem_insert.mp h).resolve_left he'))))
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (abs_sub_le _ _ _).trans (add_le_add hx hy)

theorem flux_decay (d : ℕ) :
    Tendsto (fun k : ℕ => (1+(k:ℝ))^d * ((box (2*k)).card:ℝ) * Gauge.flux k)
      atTop (𝓝 0) := by
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one (d+3)
    (by norm_num : 0 ≤ (3/4:ℝ)) (by norm_num)).const_mul
      ((2:ℝ)^d * 5^3 * (216*2^6))
  rw [mul_zero] at ht
  refine squeeze_zero' (.of_forall fun k =>
    mul_nonneg (by positivity) (Gauge.flux_nonneg k)) ?_ ht
  filter_upwards [Reach.eventually_geometric 0,eventually_ge_atTop 1] with k h hk
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : (1+(k:ℝ))^d ≤ (2*k:ℝ)^d :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h₂ : ((box (2*k)).card:ℝ) ≤ (5*k:ℝ)^3 := by
    refine (box_card_cast (2*k)).le.trans ?_
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  refine (mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity)) h
    (Gauge.flux_nonneg k) (by positivity)).trans_eq ?_
  rw [pow_add,mul_pow,mul_pow]
  ring

end UniqueCFT.Report.Null
end
