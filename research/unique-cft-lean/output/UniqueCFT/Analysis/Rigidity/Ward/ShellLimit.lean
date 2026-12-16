module

public import UniqueCFT.Analysis.Rigidity.Ward.ShellAverage
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-! Once the finite differences remove the growing orders, the
remaining shell increments are summable uniformly on the compact
family. The explicit tail estimate starts at the same index as the
given increment estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Set Filter
open scoped Topology

variable {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {S : Set X} {u : X → ℕ → V} {C r : ℝ} {l : List ℝ}

theorem average_uniform_bound (hr : r ∈ Ico 0 1)
    (h : ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, ‖average l (difference 1 (u x)) n‖ ≤ C*r^n) :
    ∃ g : X → V, TendstoUniformlyOn (fun n x => average l (u x) n) g atTop S ∧
      ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, dist (average l (u x) n) (g x) ≤ C*r^n/(1-r) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let v (x : X) (n : ℕ) := average l (u x) (N+n)
  let g (x : X) := limUnder atTop (v x)
  have hd (x : X) (hx : x ∈ S) (n : ℕ) :
      dist (v x n) (v x (n+1)) ≤ C*r^N*r^n := by
    have hu := hN (N+n) (Nat.le_add_right _ _) x hx
    rw [average_difference,difference_apply,one_smul,← dist_eq_norm,dist_comm,pow_add,
      ← mul_assoc] at hu
    exact hu
  have hb : ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, dist (average l (u x) n) (g x) ≤ C*r^n/(1-r) := by
    filter_upwards [eventually_ge_atTop N] with n hn x hx
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric r (C*r^N) hr.2 (hd x hx))
    rw [show g x = a from ha.limUnder_eq,pow_add,← mul_assoc]
    exact dist_le_of_le_geometric_of_tendsto _ _ hr.2 (hd x hx) ha k
  refine ⟨g,Metric.tendstoUniformlyOn_iff.mpr ?_,hb⟩
  intro ε hε
  have ht : Tendsto (fun n : ℕ => C*r^n/(1-r)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_div] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.1 hr.2).const_mul C).div_const (1-r)
  filter_upwards [hb,ht.eventually (gt_mem_nhds hε)] with n hn he x hx
  exact (dist_comm _ _).trans_lt ((hn x hx).trans_lt he)

theorem average_uniform (hr : r ∈ Ico 0 1)
    (h : ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, ‖average l (difference 1 (u x)) n‖ ≤ C*r^n) :
    ∃ g : X → V, TendstoUniformlyOn (fun n x => average l (u x) n) g atTop S := by
  obtain ⟨g,hg,_⟩ := average_uniform_bound hr h
  exact ⟨g,hg⟩

theorem Window.uniform {ι : Type*} {s : Finset ι} {q : ι → ℝ} {m : ι → ℕ}
    {U : ι → X → ℕ → V} (hl : Window s q m l) (hr : r ∈ Ico 0 1) (hC : 0 ≤ C)
    (hU : ∀ i ∈ s, ∀ x ∈ S, Order (q i) (m i) (U i x))
    (h : ∀ᶠ n : ℕ in atTop, ∀ x ∈ S,
      ‖u x (n+1) - u x n - ∑ i ∈ s, U i x n‖ ≤ C*r^n) :
    ∃ g : X → V, TendstoUniformlyOn (fun n x => average l (u x) n) g atTop S := by
  obtain ⟨_,_,ht⟩ := hl.geometric (u := fun x => difference 1 (u x)) hr.1 hC hU (by
    simpa only [difference_apply,one_smul] using h)
  exact average_uniform hr ht

end UniqueCFT.Rigidity.Ward
end
