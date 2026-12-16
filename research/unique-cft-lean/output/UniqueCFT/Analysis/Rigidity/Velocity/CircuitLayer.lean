module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitCost
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.BigOperators

/-! One step of dimension reduction. Project out the scalar direction,
split each small projected circuit and flatten the resulting packets.
All intermediate constants are fixed before choosing the path. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def Bound (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (N : ℕ) (C : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (d : ℕ → ℝ) (n : ℕ) (z : ι → ℕ) (v : ι → Y) (w : ι → ℝ),
    (∀ k, 0 ≤ d k) → (∀ i, z i ≤ n) → (∀ i, 0 ≤ w i) → net v w = 0 →
    ∃ (m : ℕ) (u : Fin m → ι → ℝ), (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = w i) ∧
      (∀ j, size (u j) ≤ N) ∧ (∀ j, net v (u j) = 0) ∧
      (∑ j, cost d n z v (u j)) ≤ C * cost d n z v w

def Cut (P : E →ₗ[ℝ] Y) (L : E →ₗ[ℝ] ℝ) (N : ℕ) (D : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (d : ℕ → ℝ) (n : ℕ) (z : ι → ℕ) (v : ι → E) (w : ι → ℝ),
    (∀ k, 0 ≤ d k) → (∀ i, z i ≤ n) → (∀ i, 0 ≤ w i) → size w ≤ N → P (net v w) = 0 →
    ∃ (m : ℕ) (u : Fin m → ι → ℝ) (a : Fin m → ℕ),
      (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = w i) ∧ (∀ j, a j ≤ n) ∧
      (∀ j, ‖P (net v (u j))‖ ≤ |L (net v (u j))|) ∧
      (∑ j, move d n z v (u j) (a j)) ≤ D * cost d n z (P ∘ v) w

def Pair (P : E →ₗ[ℝ] Y) (L : E →ₗ[ℝ] ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (d : ℕ → ℝ) (n : ℕ) (z : ι → ℕ) (v : ι → E),
    (∀ k, 0 ≤ d k) → (∀ i, z i ≤ n) → (∀ i, ‖P (v i)‖ ≤ |L (v i)|) → net v 1 = 0 →
    ∃ (m : ℕ) (u : Fin m → ι → ℝ) (a : Fin m → ℕ),
      (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = 1) ∧ (∀ j, a j ≤ n) ∧
      (∀ j, size (u j) ≤ 2) ∧ (∀ j, L (net v (u j)) = 0) ∧
      (∑ j, move d n z v (u j) (a j)) ≤ 2 * cost d n z (L ∘ v) 1

variable {N : ℕ} {C D : ℝ} {P : E →ₗ[ℝ] Y} {L : E →ₗ[ℝ] ℝ}
    {ι : Type} [Fintype ι] {d : ℕ → ℝ} {n : ℕ} {z : ι → ℕ} {v : ι → E} {w : ι → ℝ}

theorem layer (hdown : Bound Y N C) (hcut : Cut P L N D) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (hd : ∀ k, 0 ≤ d k)
    (hz : ∀ i, z i ≤ n) (hw : ∀ i, 0 ≤ w i) (hn : net v w = 0) :
    ∃ (κ : Type) (_ : Fintype κ) (u : κ → ι → ℝ) (a : κ → ℕ),
      (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = w i) ∧ (∀ j, a j ≤ n) ∧
      (∀ j, size (u j) ≤ N) ∧ (∀ j, ‖P (net v (u j))‖ ≤ |L (net v (u j))|) ∧
      (∑ j, move d n z v (u j) (a j)) ≤ D*C * cost d n z v w := by
  obtain ⟨m,u,hu,hs,hm,he,hc⟩ := hdown d n z (P ∘ v) w hd hz hw
    (by rw [net_map,hn,map_zero])
  choose q U a hU h₁ h₂ h₃ h₄ using fun j => hcut d n z v (u j) hd hz (hu j) (hm j)
    (by rw [← net_map,he])
  refine ⟨Σ j, Fin (q j),inferInstance,fun j => U j.1 j.2,fun j => a j.1 j.2,
    fun j => hU j.1 j.2,?_,fun j => h₂ j.1 j.2,?_,fun j => h₃ j.1 j.2,?_⟩
  · intro i
    rw [Fintype.sum_sigma]
    simp only [h₁,hs]
  · intro j
    exact (size_split (hU j.1) (h₁ j.1) j.2).trans (hm j.1)
  rw [Fintype.sum_sigma,mul_assoc]
  refine (sum_le_sum fun j _ => h₄ j).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (hc.trans (mul_le_mul_of_nonneg_left (cost_map hd n z v w P hP) hC)) hD

end UniqueCFT.Rigidity.Velocity.Circuit
end
