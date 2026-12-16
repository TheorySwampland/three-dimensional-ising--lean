module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitMoment
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitCompress
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compress currents together with their moments. A common positive
rescaling of the last coordinate controls the cost on paths of any
diameter without changing the two balance identities. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p J : ℕ → E} {l : ℕ → ℝ} {n : ℕ} {s : ℝ}

private theorem pair_le (x y : E) (hs : 0 ≤ s) (hy : s*‖y‖ ≤ 1) :
    ‖WithLp.toLp 2 (x,s*⟪x,y⟫)‖ ≤ 2*‖x‖ := by
  have hm : ‖s*⟪x,y⟫‖ ≤ ‖x‖ := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hs]
    refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hs).trans ?_
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (norm_nonneg _) hy
  apply le_of_sq_le_sq _ (by positivity)
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖x‖^2 + ‖s*⟪x,y⟫‖^2 ≤ _
  linarith only [sq_nonneg ‖x‖,pow_le_pow_left₀ (norm_nonneg _) hm 2]

theorem moment_lift_cost_active (h : ∀ k, (∑ i ∈ range (k+1), J i) = l k • (p (k+1)-p k))
    (hs : 0 ≤ s) (hp : ∀ k < n, l k ≠ 0 → s*‖p k‖ ≤ 1) :
    cost (fun i => ‖p (i+1)-p i‖) n Fin.val
      (fun i : Fin (n+1) => momentLift p J l s i) 1 ≤ 2*fare p J n := by
  rw [cost,fare,mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [flow_path (momentLift p J l s) (mem_range.mp hk).le,moment_lift_sum h,h,mul_left_comm]
  by_cases he : l k = 0
  · simp only [he,zero_smul,inner_zero_left,mul_zero,norm_zero]
    rw [show WithLp.toLp 2 ((0:E),(0:ℝ)) = 0 from rfl,norm_zero,mul_zero]
  exact mul_le_mul_of_nonneg_left (pair_le _ _ hs (hp k (mem_range.mp hk) he)) (norm_nonneg _)

theorem moment_lift_cost (h : ∀ k, (∑ i ∈ range (k+1), J i) = l k • (p (k+1)-p k))
    (hs : 0 ≤ s) (hp : ∀ k < n, s*‖p k‖ ≤ 1) :
    cost (fun i => ‖p (i+1)-p i‖) n Fin.val
      (fun i : Fin (n+1) => momentLift p J l s i) 1 ≤ 2*fare p J n :=
  moment_lift_cost_active h hs (fun k hk _ => hp k hk)

theorem moment_lift_net (h : ∀ k, (∑ i ∈ range (k+1), J i) = l k • (p (k+1)-p k))
    (hl : l n = 0) :
    net (fun i : Fin (n+1) => momentLift p J l s i) 1 = 0 := by
  rw [net_path (momentLift p J l s),moment_lift_sum h,hl,zero_smul,inner_zero_left,mul_zero]
  rfl

theorem moment_split (hs : Sparse (MomentSpace E)) :
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ (p J : ℕ → E) (l : ℕ → ℝ) (n : ℕ),
      (∀ k, (∑ i ∈ range (k+1), J i) = l k • (p (k+1)-p k)) → l n = 0 →
      let v := fun i : Fin (n+1) => J i
      ∃ (m : ℕ) (u : Fin m → Fin (n+1) → ℝ),
        (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = 1) ∧ (∀ j, size (u j) ≤ N) ∧
        (∀ j, net v (u j) = 0) ∧
        (∑ j, cost (fun i => ‖p (i+1)-p i‖) n Fin.val v (u j)) ≤ C*fare p J n ∧
        (∀ j, (∑ i, u j i * ⟪v i,p i⟫) = -(∑ i, u j i * credit p l i)) := by
  obtain ⟨N,C,hC,hcomp⟩ := hs
  refine ⟨N,C*2,by positivity,?_⟩
  intro p J l n hh hl v
  let R := (∑ k ∈ range n, ‖p k‖)+1
  have hR : 0 < R := by unfold R; positivity
  have hp (k : ℕ) (hk : k < n) : R⁻¹*‖p k‖ ≤ 1 := by
    rw [inv_mul_le_iff₀ hR,mul_one]
    exact (single_le_sum (f := fun i => ‖p i‖) (fun _ _ => norm_nonneg _) (mem_range.mpr hk)).trans
      (le_add_of_nonneg_right zero_le_one)
  let V := fun i : Fin (n+1) => momentLift p J l R⁻¹ i
  let d := fun i => ‖p (i+1)-p i‖
  have hV : net V 1 = 0 := moment_lift_net hh hl
  obtain ⟨m,u,hu,he,hsize,hzero,hcost⟩ := hcomp d n Fin.val V 1
    (fun _ => norm_nonneg _) (fun i => Nat.le_of_lt_succ i.isLt) (fun _ => zero_le_one) hV
  have hb (j : Fin m) := moment_balanced (p := p) (J := J) (l := l)
    (inv_ne_zero hR.ne') (hzero j)
  refine ⟨m,u,hu,he,hsize,fun j => (hb j).1,?_,fun j => (hb j).2⟩
  rw [mul_assoc]
  refine le_trans (sum_le_sum fun j _ => ?_) (hcost.trans
    (mul_le_mul_of_nonneg_left (moment_lift_cost hh (inv_pos.mpr hR).le hp) hC))
  exact cost_map (fun k => norm_nonneg (p (k+1)-p k)) n Fin.val V (u j)
    (WithLp.fstₗ 2 ℝ E ℝ) (fun x => WithLp.norm_fst_le E x)

theorem moment_current (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ (F : E → ℝ) (p : ℕ → E) (l b a : ℕ → ℝ)
      (n : ℕ), l n = 0 → (∀ i, 0 ≤ l i) →
      let J := fun i : Fin (n+1) => current F p l b a i
      ∃ (m : ℕ) (u : Fin m → Fin (n+1) → ℝ),
        (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = 1) ∧ (∀ j, size (u j) ≤ N) ∧
        (∀ j, net J (u j) = 0) ∧
        (∑ j, cost (fun i => ‖p (i+1)-p i‖) n Fin.val J (u j)) ≤
          C * ∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2 ∧
        (∀ j, (∑ i, u j i * ⟪J i,p i⟫) = -(∑ i, u j i * credit p l i)) := by
  obtain ⟨N,C,hC,h⟩ := moment_split (compress (MomentSpace E))
  refine ⟨N,C,hC,?_⟩
  intro F p l b a n hl hℓ J
  obtain ⟨m,u,hu,hs,hsize,hnet,hb,hm⟩ :=
    h p (current F p l b a) l n (current_sum F p l b a) hl
  rw [fare_current F p b a hℓ] at hb
  exact ⟨m,u,hu,hs,hsize,hnet,hb,hm⟩

end UniqueCFT.Rigidity.Velocity.Circuit
end
