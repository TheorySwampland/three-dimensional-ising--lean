module

public import UniqueCFT.Lattice.Fusion.Linear
public import UniqueCFT.Lattice.Fusion.Survival
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A Laplace comparison for an arbitrary choice of weighted marks

Induction over the marks turns the exponential of the total occupation
into a convex mixture of exact avoidance indicators. The mixing weights
are independent of all currents and both endpoints.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (g : Graph V E) {D B : Finset V} {a b : V}
    {ι κ : Type*} (I : Finset ι) (x y : ι → V) (w : ι → ℝ)

private def marked (S : Finset κ) (z : κ → V) (p : κ → ℝ) (W K : Finset V) : ℝ :=
  if Disjoint K W then Real.exp (-visits S z p K) else 0

omit [Fintype V] in
private theorem marked_insert [DecidableEq κ] {S : Finset κ} {i : κ} (hi : i ∉ S)
    (z : κ → V) (p : κ → ℝ) (W : Finset V) :
    marked (insert i S) z p W =
      Real.exp (-p i) • marked S z p W +
      (1 - Real.exp (-p i)) • marked S z p (insert (z i) W) := by
  funext K
  by_cases hd : Disjoint K W
  · by_cases hz : z i ∈ K
    · simp [marked, visits, hd, hz, Finset.disjoint_insert_right, Finset.sum_insert hi,
        Real.exp_add, mul_comm]
    · simp [marked, visits, hd, hz, Finset.disjoint_insert_right, Finset.sum_insert hi]
      ring
  · simp [marked, hd, Finset.disjoint_insert_right]

theorem laplace_le_sum (hB : B ⊆ D) (hab : ∀ v ∈ D, v ∉ B → v = a ∨ v = b)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (hc : ∀ U ⊆ B, g.corrIn (D \ U) a b ≤
      ∑ i ∈ I, w i * g.corrIn (B \ U) (x i) (y i))
    (S : Finset κ) (z : κ → V) (p : κ → ℝ)
    (hz : ∀ j ∈ S, z j ∈ B) (hp : ∀ j ∈ S, 0 ≤ p j) :
    leg g D a b (fun K => Real.exp (-visits S z p K)) ≤
      ∑ i ∈ I, w i * leg g B (x i) (y i) (fun K => Real.exp (-visits S z p K)) := by
  suffices h : ∀ W ⊆ B, leg g D a b (marked S z p W) ≤
      ∑ i ∈ I, w i * leg g B (x i) (y i) (marked S z p W) by
    have he : marked S z p ∅ = (fun K => Real.exp (-visits S z p K)) := by
      ext; simp [marked]
    simpa only [he] using h ∅ (Finset.empty_subset _)
  induction S using Finset.induction_on with
  | empty =>
    intro W hW
    have e : marked (∅ : Finset κ) z p W =
        fun K => if Disjoint K W then (1 : ℝ) else 0 := by ext; simp [marked, visits]
    rw [e]
    exact avoid_le_sum g I x y w hB hab hw hc hW
  | @insert j S hj ih =>
    intro W hW
    have ih' := ih (fun k hk => hz k (Finset.mem_insert_of_mem hk))
      (fun k hk => hp k (Finset.mem_insert_of_mem hk))
    have hd := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (hp j (Finset.mem_insert_self ..))))
    have hb := ih' (insert (z j) W) (Finset.insert_subset
      (hz j (Finset.mem_insert_self ..)) hW)
    simp only [marked_insert hj, map_add, map_smul, smul_eq_mul, mul_add,
      Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · apply (mul_le_mul_of_nonneg_left (ih' W hW) (Real.exp_pos _).le).trans_eq
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    · apply (mul_le_mul_of_nonneg_left hb hd).trans_eq
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

end UniqueCFT.Fusion

end
