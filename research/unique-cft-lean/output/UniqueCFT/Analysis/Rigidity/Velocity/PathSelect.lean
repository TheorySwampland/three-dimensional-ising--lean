module

public import UniqueCFT.Analysis.Rigidity.Velocity.PathCriterion
public import UniqueCFT.Analysis.Rigidity.Velocity.PathSample
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitCompress
import Mathlib.Tactic.Ring

/-! The finite-sample principle for a path of arbitrary length.
The loss in the Lipschitz bound depends only on the range space.
A minimizing choice at each vertex tests all positive packets at
once, even when the same vertex occurs in several packets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Path

open Finset Circuit
open scoped RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n N : ℕ} {K : ℕ → Set E} {L : ℝ} {p : ℕ → E}

omit [FiniteDimensional ℝ E] in
theorem Samples.minimizer (hs : Samples p K n N L) (hk : ∀ i ≤ n, IsCompact (K i))
    (J : ℕ → E) : ∃ V : ℕ → E, (∀ i ≤ n, V i ∈ K i) ∧ minimize K J V n := by
  have h (i : ℕ) : ∃ v, i ≤ n → v ∈ K i ∧ ∀ x ∈ K i, ⟪J i,v⟫ ≤ ⟪J i,x⟫ := by
    by_cases hi : i ≤ n
    · obtain ⟨W,hW,_⟩ := hs {i} (by simp) (by simpa using hi)
      obtain ⟨v,hv,hv'⟩ := (hk i hi).exists_isMinOn ⟨_,hW i (mem_singleton_self _)⟩
        ((continuous_const (y := J i)).inner (𝕜 := ℝ) continuous_id).continuousOn
      exact ⟨v,fun _ => ⟨hv,fun _ hx => hv' hx⟩⟩
    exact ⟨0,fun h => (hi h).elim⟩
  choose V hv using h
  exact ⟨V,fun i hi => (hv i hi).1,fun i hi => (hv i hi).2⟩

theorem selection (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ N : ℕ, ∃ D ≥ (0:ℝ), ∀ (n : ℕ) (p : ℕ → E) (K : ℕ → Set E) (L : ℝ),
      (∀ i ≤ n, IsCompact (K i)) → (∀ i ≤ n, Convex ℝ (K i)) →
      0 ≤ L → Samples p K n N L →
      ∃ V : ℕ → E, (∀ i ≤ n, V i ∈ K i) ∧
        ∀ i < n, ‖V (i+1)-V i‖ ≤ (D*L)*‖p (i+1)-p i‖ := by
  obtain ⟨N,D,hD,h⟩ := Circuit.compress E
  refine ⟨N,D,hD,?_⟩
  intro n p K L hk hc hL hs
  refine criterion p hk hc (mul_nonneg hD hL) (fun J hJ => ?_)
  obtain ⟨V,hV,hm⟩ := hs.minimizer hk J
  refine ⟨V,hV,?_⟩
  let d := fun i => ‖p (i+1)-p i‖
  let v := fun i : Fin (n+1) => J i.val
  obtain ⟨m,u,hu,h1,hsize,hzero,hcost⟩ := h d n Fin.val v 1
    (fun _ => norm_nonneg _) (fun i => Nat.le_of_lt_succ i.isLt) (fun _ => zero_le_one)
    ((net_path J n).trans hJ)
  have hx := sum_le_sum (s := univ) fun j _ =>
    hs.packet hL hm (hu j) (hsize j) (hzero j)
  rw [sum_comm,← mul_sum] at hx
  simp only [← sum_mul,h1,Pi.one_apply,one_mul] at hx
  rw [← Fin.sum_univ_eq_sum_range]
  refine hx.trans ((mul_le_mul_of_nonneg_left hcost hL).trans_eq ?_)
  rw [show cost d n Fin.val v 1 = fare p J n from cost_path p J n]
  ring

end UniqueCFT.Rigidity.Velocity.Path
end
