module

public import UniqueCFT.Analysis.Scaling.Decay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Recovering convergence from an observed orbit

A fixed number of steps contracts the unobserved error up to an
observed displacement. Iterating a bound on all pairs of late times
gives a Cauchy criterion without a summability assumption on the errors.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Scaling

open Set Filter Metric
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : E →L[ℝ] E} {q : E →L[ℝ] F}
    {x : E} {y : F} {m : ℕ} {C : ℝ}

omit [CompleteSpace E] in
private theorem bounded_steps (hm : 0 < m) (hC : 0 ≤ C)
    (hb : ∀ v : E, ‖(A^m) v‖ ≤ ‖v‖/2 + C * ‖q (A v)‖)
    (hy : Tendsto (fun n : ℕ => q ((A^n) x)) atTop (𝓝 y)) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, ‖(A^n) x‖ ≤ D := by
  obtain ⟨B,hB⟩ := hy.norm.bddAbove_range
  have hb' (i : ℕ) : ‖q ((A^i) x)‖ ≤ B := hB (mem_range_self i)
  have hp : 0 ≤ B := (norm_nonneg _).trans (hb' 0)
  let D := 1 + (∑ i ∈ Finset.range m, ‖(A^i) x‖) + 2*C*B
  have hu : 0 ≤ ∑ i ∈ Finset.range m, ‖(A^i) x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨D,by unfold D; positivity,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n m with h|h
    · have hh := Finset.single_le_sum (f := fun i : ℕ => ‖(A^i) x‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr h)
      unfold D
      linarith only [hh,mul_nonneg hC hp]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have hh := ih k (by omega)
    have he := hb' (k+1)
    rw [pow_succ',mul_apply_eq_comp] at he
    rw [pow_add,mul_apply_eq_comp]
    refine (hb _).trans ?_
    unfold D at hh ⊢
    linarith only [hh,hu,mul_le_mul_of_nonneg_left he hC]

omit [CompleteSpace E] in
private theorem cauchy_steps (hC : 0 ≤ C)
    (hb : ∀ v : E, ‖(A^m) v‖ ≤ ‖v‖/2 + C * ‖q (A v)‖)
    (hy : Tendsto (fun n : ℕ => q ((A^n) x)) atTop (𝓝 y))
    {D : ℝ} (hd : 0 < D) (hD : ∀ n : ℕ, ‖(A^n) x‖ ≤ D) :
    CauchySeq (fun n : ℕ => (A^n) x) := by
  let b (k : ℕ) := (3/4 : ℝ)^k * (2*D)
  have he (k : ℕ) : ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, dist ((A^i) x) ((A^j) x) ≤ b k := by
    induction k with
    | zero =>
      refine ⟨0,fun i _ j _ => ?_⟩
      rw [dist_eq_norm,show b 0 = 2*D by simp [b]]
      exact (norm_sub_le _ _).trans (by linarith only [hD i,hD j])
    | succ k ih =>
      have hk : 0 < b k := by unfold b; positivity
      obtain ⟨N,hN⟩ := ih
      obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp (hy.const_smul C).cauchySeq (b k/4) (by positivity)
      refine ⟨m + max N M, fun i hi j hj => ?_⟩
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ i by omega)
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ j by omega)
      have hp := hN a (by omega) d (by omega)
      have hq := hM (a+1) (by omega) (d+1) (by omega)
      rw [dist_eq_norm] at hp
      rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg hC,pow_succ',pow_succ',
        mul_apply_eq_comp,mul_apply_eq_comp] at hq
      have hh := hb ((A^a) x - (A^d) x)
      rw [map_sub,map_sub,map_sub] at hh
      rw [dist_eq_norm,pow_add,pow_add,mul_apply_eq_comp,mul_apply_eq_comp,
        show b (k+1) = 3/4*b k by unfold b; rw [pow_succ']; ring]
      linarith only [hp,hq,hh]
  have hl : Tendsto b atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).mul_const (2*D)
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := (hl.eventually_lt_const hε).exists
  obtain ⟨N,hN⟩ := he k
  exact ⟨N,fun i hi j hj => (hN i hi j hj).trans_lt hk⟩

theorem detect_limit (hA : IsCompactOperator A)
    (hq : ∀ v : E, q v = 0 → Tendsto (fun n : ℕ => (A^n) v) atTop (𝓝 0))
    (hy : Tendsto (fun n : ℕ => q ((A^n) x)) atTop (𝓝 y)) :
    ∃ z : E, Tendsto (fun n : ℕ => (A^n) x) atTop (𝓝 z) ∧ q z = y ∧ A z = z := by
  obtain ⟨_,hm,_,hC,hb⟩ := compact_defect hA hq
  obtain ⟨_,hd,hD⟩ := bounded_steps hm hC hb hy
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete (cauchy_steps hC hb hy hd hD)
  refine ⟨z,hz,tendsto_nhds_unique ((q.continuous.tendsto z).comp hz) hy,?_⟩
  have ht := (tendsto_add_atTop_iff_nat 1).mpr hz
  simp only [pow_succ',mul_apply_eq_comp] at ht
  exact tendsto_nhds_unique ((A.continuous.tendsto z).comp hz) ht

theorem detect_zero (hA : IsCompactOperator A)
    (hq : ∀ v : E, q v = 0 → Tendsto (fun n : ℕ => (A^n) v) atTop (𝓝 0))
    (hy : Tendsto (fun n : ℕ => q ((A^n) x)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (A^n) x) atTop (𝓝 0) := by
  obtain ⟨z,hz,he,hf⟩ := detect_limit hA hq hy
  have hp (n : ℕ) : (A^n) z = z := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_apply_eq_comp,ih,hf]
  have hu := hq z he
  simp only [hp] at hu
  rwa [tendsto_nhds_unique tendsto_const_nhds hu] at hz

end UniqueCFT.Scaling
end
