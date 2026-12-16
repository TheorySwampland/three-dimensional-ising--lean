module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitMomentBound
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed finite-dimensional family of extra charges can be
balanced together with the physical charges. The only requirement
is zero auxiliary flow at each zero of the original flow. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {n : ℕ} {J : ℕ → E} {g : ℕ → G} {s : ℝ}

private def pairs (J : ℕ → E) (g : ℕ → G) (s : ℝ) (i : ℕ) :=
  WithLp.toLp 2 (J i,s • g i)

private theorem pair_sum (k : ℕ) :
    (∑ i ∈ range (k+1), pairs J g s i) =
      WithLp.toLp 2 ((∑ i ∈ range (k+1), J i),s • ∑ i ∈ range (k+1), g i) := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ E G).injective
  rw [map_sum,smul_sum]
  apply Prod.ext
  · rw [Prod.fst_sum]
    rfl
  rw [Prod.snd_sum]
  rfl

private theorem pair_zero (hs : s ≠ 0) {w : Fin (n+1) → ℝ}
    (h : net (fun i : Fin (n+1) => pairs J g s i) w = 0) :
    net (fun i => J i.val) w = 0 ∧ net (fun i => g i.val) w = 0 := by
  have hx := congrArg (WithLp.fstₗ 2 ℝ E G) h
  have hy := congrArg (WithLp.sndₗ 2 ℝ E G) h
  rw [← net_map,map_zero] at hx hy
  refine ⟨hx,?_⟩
  have he : s • net (fun i => g i.val) w = (0:G) := by
    rw [net,smul_sum,← hy,net]
    exact sum_congr rfl fun i _ => smul_comm s (w i) (g i)
  exact (smul_eq_zero.mp he).resolve_left hs

omit [InnerProductSpace ℝ E] in
private theorem pair_bound (x : E) (y : G) (hs : 0 ≤ s) (hy : s * ‖y‖ ≤ ‖x‖) :
    ‖WithLp.toLp 2 (x,s • y)‖ ≤ 2*‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖x‖^2 + ‖s • y‖^2 ≤ _
  rw [norm_smul_of_nonneg hs]
  linarith only [sq_nonneg ‖x‖,pow_le_pow_left₀ (by positivity) hy 2]

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ G] in
private theorem shrink (x : ℕ → E) (y : ℕ → G)
    (h : ∀ k < n, x k = 0 → y k = 0) :
    ∃ s > (0:ℝ), ∀ k < n, s * ‖y k‖ ≤ ‖x k‖ := by
  let R := (∑ k ∈ range n, ‖y k‖ / ‖x k‖)+1
  have hR : 0 < R := by unfold R; positivity
  refine ⟨R⁻¹,inv_pos.mpr hR,fun k hk => ?_⟩
  by_cases he : x k = 0
  · rw [h k hk he,norm_zero,mul_zero,he,norm_zero]
  rw [inv_mul_le_iff₀ hR,← div_le_iff₀ (norm_pos_iff.mpr he)]
  exact (single_le_sum (f := fun i => ‖y i‖ / ‖x i‖) (fun _ _ => by positivity)
    (mem_range.mpr hk)).trans (le_add_of_nonneg_right zero_le_one)

theorem extra_uniform (E G : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] :
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ (J : ℕ → E) (g : ℕ → G) (n : ℕ),
      (∑ i ∈ range (n+1), J i) = 0 →
      (∀ k ≤ n, (∑ i ∈ range (k+1), J i) = 0 → (∑ i ∈ range (k+1), g i) = 0) →
      let v := fun i : Fin (n+1) => J i
      ∃ (m : ℕ) (u : Fin m → Fin (n+1) → ℝ),
        (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = 1) ∧ (∀ j, size (u j) ≤ N) ∧
        (∀ j, net v (u j) = 0) ∧
        (∀ k < n, (∑ j, ‖flow Fin.val v (u j) k‖) ≤ C*‖flow Fin.val v 1 k‖) ∧
        (∀ j, net (fun i : Fin (n+1) => g i) (u j) = 0) := by
  obtain ⟨N,C,hC,hcomp⟩ := (compress (WithLp 2 (E × G))).uniform
  refine ⟨N,C*2,by positivity,?_⟩
  intro J g n hj h v
  obtain ⟨s,hs,hb⟩ := shrink (n := n) (fun k => ∑ i ∈ range (k+1), J i)
    (fun k => ∑ i ∈ range (k+1), g i) (fun k hk => h k hk.le)
  let V := fun i : Fin (n+1) => pairs J g s i
  have hV : net V 1 = 0 := by
    rw [net_path (pairs J g s),pair_sum,hj,h n le_rfl hj,smul_zero]
    rfl
  obtain ⟨m,u,hu,he,hsize,hzero,hcost⟩ := hcomp n Fin.val V 1
    (fun i => Nat.le_of_lt_succ i.isLt) (fun _ => zero_le_one) hV
  have ht (j) := pair_zero (J := J) (g := g) hs.ne' (hzero j)
  refine ⟨m,u,hu,he,hsize,fun j => (ht j).1,?_,fun j => (ht j).2⟩
  intro k hk
  have hh : ‖flow Fin.val V 1 k‖ ≤ 2*‖flow Fin.val v 1 k‖ := by
    rw [flow_path (pairs J g s) hk.le,flow_path J hk.le,pair_sum]
    exact pair_bound _ _ hs.le (hb k hk)
  rw [mul_assoc]
  refine le_trans (sum_le_sum fun j _ => ?_) ((hcost k hk).trans
    (mul_le_mul_of_nonneg_left hh hC))
  change ‖flow Fin.val ((WithLp.fstₗ 2 ℝ E G) ∘ V) (u j) k‖ ≤ _
  rw [flow_map]
  exact WithLp.norm_fst_le E _

theorem uniform_cost {ι κ : Type*} [Fintype ι] [Fintype κ]
    {z : ι → ℕ} {v : ι → E} {u : κ → ι → ℝ} {D : ℝ}
    (h : ∀ k < n, (∑ j, ‖flow z v (u j) k‖) ≤ D*‖flow z v 1 k‖)
    {d : ℕ → ℝ} (hd : ∀ k, 0 ≤ d k) :
    (∑ j, cost d n z v (u j)) ≤ D*cost d n z v 1 := by
  unfold cost
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [← mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h k (mem_range.mp hk)) (hd k)

theorem extra (E G : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] :
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ (J : ℕ → E) (g : ℕ → G) (d : ℕ → ℝ) (n : ℕ),
      (∀ k, 0 ≤ d k) → (∑ i ∈ range (n+1), J i) = 0 →
      (∀ k ≤ n, (∑ i ∈ range (k+1), J i) = 0 → (∑ i ∈ range (k+1), g i) = 0) →
      let v := fun i : Fin (n+1) => J i
      ∃ (m : ℕ) (u : Fin m → Fin (n+1) → ℝ),
        (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = 1) ∧ (∀ j, size (u j) ≤ N) ∧
        (∀ j, net v (u j) = 0) ∧
        (∑ j, cost d n Fin.val v (u j)) ≤ C*cost d n Fin.val v 1 ∧
        (∀ j, net (fun i : Fin (n+1) => g i) (u j) = 0) := by
  obtain ⟨N,C,hC,hcomp⟩ := extra_uniform E G
  refine ⟨N,C,hC,?_⟩
  intro J g d n hd hj h v
  obtain ⟨m,u,hu,he,hsize,hzero,hcost,hg⟩ := hcomp J g n hj h
  exact ⟨m,u,hu,he,hsize,hzero,uniform_cost hcost hd,hg⟩

end UniqueCFT.Rigidity.Velocity.Circuit
end
