module

public import UniqueCFT.Lattice.Mirror.Spin
public import NonGaussianQFT.Grid.Fold

/-! The full Gibbs action becomes the sum of two independent zero-field
actions at double coupling. A crossing edge has opposite signs in the
two reflected copies, so it contributes zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent RandomCurrent.Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

variable (M : FoldedGraph V E)

/-- The Boltzmann action is the sum of the two reflected half-actions. -/
def Splits : Prop := ∀ σ, M.full.action Finset.univ σ =
  M.half.action M.front σ + M.half.action M.front (σ ∘ M.flip)

theorem splits_foldedBox (r : ℕ) (i : Fin 3) : Splits (Grid.foldedBox r i) := by
  intro σ
  let B := Grid.foldedBox r i
  rw [← B.both_side]
  exact Grid.BoxFold.join B.side (Finset.Subset.refl B.side) B.side
    (Finset.Subset.refl B.side) σ

theorem sectors_disjoint (S : Finset V) : Disjoint (S ∪ M.plane) (M.side \ S) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨hs, hns⟩ := Finset.mem_sdiff.mp hy
  exact Finset.disjoint_left.mp M.disjoint hs ((Finset.mem_union.mp hx).resolve_left hns)

theorem sector_complement (S : Finset V) : M.front \ (S ∪ M.plane) = M.side \ S := by
  ext x
  simp only [FoldedGraph.front, Finset.mem_sdiff, Finset.mem_union]
  have hn : x ∈ M.side → x ∉ M.plane := fun h => Finset.disjoint_left.mp M.disjoint h
  tauto

theorem reflected_sign (S : Finset V) (σ : V → Bool) {x : V} (hx : x ∈ M.front) :
    FiniteSpin.sign (assemble M S σ (M.flip x)) =
      if x ∈ S ∪ M.plane then FiniteSpin.sign (σ x) else -FiniteSpin.sign (σ x) := by
  rcases Finset.mem_union.mp hx with hs | hp
  · rw [assemble_flip M S σ hs]
    have hn := Finset.disjoint_left.mp M.disjoint hs
    by_cases h : x ∈ S <;> cases σ x <;> simp [FiniteSpin.sign, h, hn]
  · rw [M.fixed x hp, assemble_front M S σ hx, ite_eq_left (Finset.mem_union_right _ hp)]

omit [Fintype V] [DecidableEq E] in
/-- Agreement and disagreement sites support separate doubled interactions. -/
theorem double_action (g : Graph V E) {D A : Finset V} (ha : A ⊆ D)
    (σ τ : V → Bool) (he : ∀ x ∈ D, FiniteSpin.sign (τ x) =
      if x ∈ A then FiniteSpin.sign (σ x) else -FiniteSpin.sign (σ x)) :
    g.action D σ + g.action D τ =
      (doubled g).action A σ + (doubled g).action (D \ A) σ := by
  have hA : (doubled g).edges A =
      (g.edges D).filter (fun e => g.left e ∈ A ∧ g.right e ∈ A) := by
    ext e
    simp only [Finset.mem_filter, mem_edges, doubled]
    exact ⟨fun h => ⟨⟨ha h.1, ha h.2⟩, h⟩, fun h => h.2⟩
  have hB : (doubled g).edges (D \ A) =
      (g.edges D).filter (fun e => g.left e ∉ A ∧ g.right e ∉ A) := by
    ext e
    simp only [Finset.mem_filter, mem_edges, doubled, Finset.mem_sdiff]
    tauto
  rw [action, action, action, action, hA, hB, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e h => ?_
  rw [he _ (g.mem_edges.mp h).1, he _ (g.mem_edges.mp h).2]
  by_cases hl : g.left e ∈ A <;> by_cases hr : g.right e ∈ A <;>
    simp [doubled, hl, hr] <;> ring

/-- Fixed points carry only the agreement spin. On the open half, every
spin belongs to exactly one of the two independent sectors. -/
theorem assemble_weight (hm : Splits M) {S : Finset V} (hs : S ⊆ M.side) (σ : V → Bool) :
    weight M.full Finset.univ (assemble M S σ) =
      weight (doubled M.half) (S ∪ M.plane) σ * weight (doubled M.half) (M.side \ S) σ := by
  have he : M.half.action M.front (assemble M S σ) = M.half.action M.front σ :=
    Real.exp_injective (weight_local M.half M.front _ _ (fun _ => assemble_front M S σ))
  have h : S ∪ M.plane ⊆ M.front := Finset.union_subset_union hs (Finset.Subset.refl _)
  unfold weight
  rw [hm, he, double_action M.half h σ (assemble M S σ ∘ M.flip)
    (fun _ => reflected_sign M S σ), sector_complement, Real.exp_add]

/-- Use the first copy on the agreement sites and the second copy on
the disagreement sites. -/
def restore (S : Finset V) (σ τ : V → Bool) : V → Bool :=
  assemble M S (fun x => if x ∈ M.side \ S then τ x else σ x)

/-- Exact spin change of variables, before normalization. It applies to
arbitrary observables on the full graph. -/
theorem sector_expansion (hm : Splits M) (F : (V → Bool) → ℝ) :
    (∑ S ∈ M.side.powerset,
      spinAvg (fun σ => spinAvg (fun τ =>
        weight (doubled M.half) (S ∪ M.plane) σ * weight (doubled M.half) (M.side \ S) τ *
          F (restore M S σ τ)))) =
      2 ^ M.side.card * spinAvg (fun σ => weight M.full Finset.univ σ * F σ) := by
  rw [← assemble_sum]
  refine Finset.sum_congr rfl fun S hs => ?_
  let f := fun σ => weight M.full Finset.univ (assemble M S σ) * F (assemble M S σ)
  rw [spinAvg_exchange (Equiv.refl V) (M.side \ S) f]
  refine congrArg spinAvg (funext fun σ => congrArg spinAvg (funext fun τ => ?_))
  let κ := fun x => if x ∈ M.side \ S then τ x else σ x
  change _ = weight M.full Finset.univ (assemble M S κ) * F (assemble M S κ)
  rw [assemble_weight M hm (Finset.mem_powerset.mp hs),
    weight_local _ _ κ σ (fun _ hx => ite_eq_right (Finset.disjoint_left.mp (sectors_disjoint M S) hx)),
    weight_local _ _ κ τ (fun _ hx => ite_eq_left hx)]
  rfl

end UniqueCFT.Mirror
end
