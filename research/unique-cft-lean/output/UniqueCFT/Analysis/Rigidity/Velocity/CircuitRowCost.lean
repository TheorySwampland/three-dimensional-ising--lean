module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitRows
import Mathlib.Tactic.FunProp

/-! Combining rows with the same support can only decrease their
total cost, separately on every cut. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset Set
open scoped Classical

variable {ι κ E : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {v : ι → E} {w : ι → ℝ} {u : κ → ι → ℝ}

def occupied (f : ι → ℝ) := Finset.univ.filter fun i => f i ≠ 0

def collect (u : κ → ι → ℝ) (s : Finset ι) :=
  ∑ j ∈ Finset.univ.filter (fun j => occupied (u j) = s), u j

theorem collect_mem (hu : ∀ j i, 0 ≤ u j i) (hs : ∀ i, ∑ j, u j i = w i)
    (hn : ∀ j, size (u j) ≤ N) (hJ : ∀ j, net v (u j) = 0) :
    collect u ∈ rows N v w := by
  refine ⟨fun s i => ?_,fun i => ?_,fun s i hi => ?_,fun s => ?_⟩
  · rw [collect,Finset.sum_apply]
    exact sum_nonneg fun j _ => hu j i
  · simp only [collect,Finset.sum_apply]
    exact (sum_fiberwise Finset.univ (fun j => occupied (u j)) (fun j => u j i)).trans (hs i)
  · rw [collect,Finset.sum_apply]
    refine sum_eq_zero fun j hj => ?_
    by_contra he
    apply hi
    rw [←(mem_filter.mp hj).2]
    exact ⟨hn j,mem_filter.mpr ⟨mem_univ i,he⟩⟩
  simp only [collect,net_sum,hJ,sum_const_zero]

theorem collect_flow (z : ι → ℕ) (v : ι → E) (u : κ → ι → ℝ) (k : ℕ) :
    ∑ s, ‖flow z v (collect u s) k‖ ≤ ∑ j, ‖flow z v (u j) k‖ := by
  rw [←sum_fiberwise Finset.univ (fun j => occupied (u j)) (fun j => ‖flow z v (u j) k‖)]
  refine sum_le_sum fun s _ => ?_
  rw [collect,flow_sum]
  exact norm_sum_le _ _

theorem collect_cost {d : ℕ → ℝ} (hd : ∀ i, 0 ≤ d i)
    (n : ℕ) (z : ι → ℕ) (v : ι → E) (u : κ → ι → ℝ) :
    ∑ s, cost d n z v (collect u s) ≤ ∑ j, cost d n z v (u j) := by
  unfold cost
  rw [sum_comm,sum_comm (s := (Finset.univ : Finset κ))]
  refine sum_le_sum fun k _ => ?_
  rw [←mul_sum,←mul_sum]
  exact mul_le_mul_of_nonneg_left (collect_flow z v u k) (hd k)

def rowCost (n : ℕ) (z : ι → ℕ) (v : ι → E) (w : ι → ℝ) (C : ℝ)
    (f : Finset ι → ι → ℝ) (k : Fin n) :=
  (∑ s, ‖flow z v (f s) k‖) - C*‖flow z v w k‖

theorem rowCost_continuous (n : ℕ) (z : ι → ℕ) (v : ι → E) (w : ι → ℝ) (C : ℝ) :
    Continuous (rowCost n z v w C) := by
  refine continuous_pi fun i => Continuous.sub ?_ continuous_const
  refine continuous_finsetSum _ fun s _ => Continuous.norm ?_
  unfold flow
  refine continuous_finsetSum _ fun j _ => ?_
  by_cases hh : z j ≤ i <;> simp only [hh,↓reduceIte] <;> fun_prop

theorem rowCost_convex (n : ℕ) (z : ι → ℕ) (v : ι → E) (w : ι → ℝ) (C : ℝ)
    (f g : Finset ι → ι → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) :
    rowCost n z v w C (a • f + b • g) ≤
      a • rowCost n z v w C f + b • rowCost n z v w C g := by
  intro k
  simp only [rowCost,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sub,sub_add_sub_comm,
    ←add_mul,he,one_mul]
  refine sub_le_sub ?_ le_rfl
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [flow_add,flow_smul,flow_smul]
  exact (norm_add_le _ _).trans_eq (by
    rw [norm_smul_of_nonneg ha,norm_smul_of_nonneg hb])

end UniqueCFT.Rigidity.Velocity.Circuit
end
