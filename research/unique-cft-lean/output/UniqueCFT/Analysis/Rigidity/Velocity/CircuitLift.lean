module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitLayer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Lift the lower-dimensional bound. First pair the packets in
the scalar direction, then decompose their projected charges once
more. This second decomposition has no remaining scalar residue. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {N : ℕ} {C D : ℝ}
    {P : E →ₗ[ℝ] Y} {L : E →ₗ[ℝ] ℝ} {ι : Type} [Fintype ι]
    {d : ℕ → ℝ} {n : ℕ} {z : ι → ℕ} {v : ι → E} {w : ι → ℝ}

theorem layer_pair (hdown : Bound Y N C) (hcut : Cut P L N D) (hpair : Pair P L)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hP : ∀ x, ‖P x‖ ≤ ‖x‖)
    (hL : ∀ x, |L x| ≤ ‖x‖) (hd : ∀ k, 0 ≤ d k)
    (hz : ∀ i, z i ≤ n) (hw : ∀ i, 0 ≤ w i) (hn : net v w = 0) :
    ∃ (m : ℕ) (u : Fin m → ι → ℝ) (a : Fin m → ℕ),
      (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = w i) ∧ (∀ j, a j ≤ n) ∧
      (∀ j, size (u j) ≤ 2*N) ∧ (∀ j, L (net v (u j)) = 0) ∧
      (∑ j, move d n z v (u j) (a j)) ≤ (3*(D*C)+2) * cost d n z v w := by
  obtain ⟨κ,hκ,u,a,hu,hs,ha,hh,hg,hcost⟩ := layer hdown hcut hC hD hP hd hz hw hn
  let V := fun j => net v (u j)
  have hv : net V 1 = 0 := (net_split v hs).trans hn
  obtain ⟨m,r,b,hr,hr₁,hb,hm,he,hq⟩ := hpair d n a V hd ha hg hv
  refine ⟨m,fun t => combine u (r t),b,fun t => combine_nonneg hu (hr t),
    combine_split hs hr₁,hb,fun t => (size_combine hh (r t)).trans
      (Nat.mul_le_mul_right N (hm t)),?_,?_⟩
  · intro t
    rw [net_combine]
    exact he t
  have hx := cost_map hd n a V 1 L (fun x => (Real.norm_eq_abs _).trans_le (hL x))
  have hy : cost d n a V 1 ≤ (∑ j, move d n z v (u j) (a j)) + cost d n z v w :=
    cost_shift hd n z v a hs
  refine (move_expand hd n z v u a hr hr₁ b).trans ?_
  refine (add_le_add_right hq _).trans ?_
  linarith only [hx,hy,hcost]

theorem bound_lift (hdown : Bound Y N C) (hcut : Cut P L N D) (hpair : Pair P L)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hP : ∀ x, ‖P x‖ ≤ ‖x‖)
    (hL : ∀ x, |L x| ≤ ‖x‖) (hPL : ∀ x, ‖x‖ ≤ ‖P x‖ + |L x|) :
    Bound E (N*(2*N)) ((3*(D*C)+2) + C*(3*(D*C)+3)) := by
  intro ι _ d n z v w hd hz hw hn
  obtain ⟨m,u,a,hu,hs,ha,hh,hg,hcost⟩ :=
    layer_pair hdown hcut hpair hC hD hP hL hd hz hw hn
  let V := fun j => net v (u j)
  have hv : net (P ∘ V) 1 = 0 := by
    rw [net_map,show net V 1 = 0 from (net_split v hs).trans hn,map_zero]
  obtain ⟨k,r,hr,hr₁,hm,he,hq⟩ :=
    hdown d n a (P ∘ V) 1 hd ha (fun _ => zero_le_one) hv
  have hr' : ∀ j, ∑ t, r t j = 1 := hr₁
  refine ⟨k,fun t => combine u (r t),fun t => combine_nonneg hu (hr t),
    combine_split hs hr',fun t => (size_combine hh (r t)).trans
      (Nat.mul_le_mul_right _ (hm t)),?_,?_⟩
  · intro t
    rw [net_combine]
    exact net_reverse V (r t) P L hPL hg (he t)
  have hx := cost_map hd n a V 1 P hP
  have hy : cost d n a V 1 ≤ (∑ j, move d n z v (u j) (a j)) + cost d n z v w :=
    cost_shift hd n z v a hs
  have hq' : (∑ t, cost d n a V (r t)) ≤ C * cost d n a (P ∘ V) 1 :=
    (sum_le_sum fun t _ => cost_reverse hd n a V (r t) P L hPL hg).trans hq
  refine (cost_expand hd n z v u a hr hr').trans ?_
  refine (add_le_add hcost (hq'.trans (mul_le_mul_of_nonneg_left
    (hx.trans (hy.trans (add_le_add_left hcost _))) hC))).trans_eq ?_
  ring

end UniqueCFT.Rigidity.Velocity.Circuit
end
