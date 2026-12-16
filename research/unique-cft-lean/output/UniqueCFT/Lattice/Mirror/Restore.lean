module

public import UniqueCFT.Lattice.Mirror.Connection

/-! Supports and symmetries after the spin change of variables. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent RandomCurrent.Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

open Mixing

variable (M : FoldedGraph V E)

/-- A set on the closed half together with its mirror image. -/
def reflectBoth (U : Finset V) : Finset V := U ∪ U.map M.flip.toEmbedding

theorem mem_reflectBoth {U : Finset V} {x : V} :
    x ∈ reflectBoth M U ↔ x ∈ U ∨ M.flip x ∈ U := by
  simp only [reflectBoth, Finset.mem_union, Finset.mem_map, Equiv.toEmbedding_apply]
  exact or_congr_right
    ⟨fun ⟨a, ha, he⟩ => by rwa [← he, M.invol], fun h => ⟨_, h, M.invol x⟩⟩

theorem restore_front (S : Finset V) (σ τ : V → Bool) {x : V} (hx : x ∈ M.front) :
    restore M S σ τ x = if x ∈ S ∪ M.plane then σ x else τ x := by
  rcases Finset.mem_union.mp hx with hs | hp
  · rw [restore_side M S σ τ hs]
    simp [Finset.disjoint_left.mp M.disjoint hs]
  · rw [restore, assemble_front M S _ hx]
    simp [hp, Finset.disjoint_right.mp M.disjoint hp]

theorem restore_reflected (S : Finset V) (σ τ : V → Bool) {x : V} (hx : x ∈ M.front) :
    restore M S σ τ (M.flip x) = if x ∈ S ∪ M.plane then σ x else !(τ x) := by
  rcases Finset.mem_union.mp hx with hs | hp
  · rw [restore_flip M S σ τ hs]
    simp [Finset.disjoint_left.mp M.disjoint hs]
  · rw [M.fixed _ hp, restore_front M S σ τ hx]
    simp [hp]

theorem restore_eq_iff (S : Finset V) (σ τ : V → Bool) {x : V} (hx : x ∈ M.front) :
    restore M S σ τ x = restore M S σ τ (M.flip x) ↔ x ∈ S ∪ M.plane := by
  rw [restore_front M S σ τ hx, restore_reflected M S σ τ hx]
  by_cases h : x ∈ S ∪ M.plane <;> cases τ x <;> simp [h]

/-- Reversing only the disagreement spins reflects the full configuration. -/
theorem restore_reverse_right (S : Finset V) (σ τ : V → Bool) :
    restore M S σ (fun x => !(τ x)) = restore M S σ τ ∘ M.flip := by
  funext x
  by_cases hx : x ∈ M.front
  · rw [Function.comp_apply, restore_front M S _ _ hx, restore_reflected M S _ _ hx]
  · have hr : M.flip x ∈ M.side := by
      have h := M.cover x
      simp only [FoldedGraph.front, Finset.mem_union] at hx
      tauto
    rw [Function.comp_apply, ← M.invol x, restore_flip M S _ _ hr, M.invol,
      restore_side M S _ _ hr]
    simp

/-- Reversing only the agreement spins gives reflection followed by spin reversal. -/
theorem restore_reverse_left (S : Finset V) (σ τ : V → Bool) :
    restore M S (fun x => !(σ x)) τ = fun x => !(restore M S σ τ (M.flip x)) := by
  funext x
  by_cases hx : x ∈ M.front
  · rw [restore_front M S _ _ hx, restore_reflected M S _ _ hx]
    split <;> simp
  · have hr : M.flip x ∈ M.side := by
      have h := M.cover x
      simp only [FoldedGraph.front, Finset.mem_union] at hx
      tauto
    rw [← M.invol x, restore_flip M S _ _ hr, M.invol, restore_side M S _ _ hr]
    split <;> simp

/-- A full-graph observable that depends only on the sites in `U`. -/
def Reads (U : Finset V) (F : (V → Bool) → ℝ) : Prop :=
  ∀ σ τ, (∀ x ∈ U, σ x = τ x) → F σ = F τ

theorem restore_local {U : Finset V} (hu : U ⊆ M.front) {F : (V → Bool) → ℝ}
    (hf : Reads (reflectBoth M U) F) (S : Finset V) (σ τ σ' τ' : V → Bool)
    (hσ : ∀ x ∈ U, σ x = σ' x) (hτ : ∀ x ∈ U, τ x = τ' x) :
    F (restore M S σ τ) = F (restore M S σ' τ') := by
  apply hf
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · rw [restore_front M S _ _ (hu h), restore_front M S _ _ (hu h), hσ x h, hτ x h]
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp h
    rw [Equiv.toEmbedding_apply, restore_reflected M S _ _ (hu hy),
      restore_reflected M S _ _ (hu hy), hσ y hy, hτ y hy]

private theorem restore_constant {U : Finset V} (hu : U ⊆ M.front)
    (S : Finset V) (σ τ : V → Bool) :
    (∀ x ∈ reflectBoth M U, ∀ y ∈ reflectBoth M U, restore M S σ τ x = restore M S σ τ y) ↔
      U ⊆ S ∪ M.plane ∧ ∀ x ∈ U, ∀ y ∈ U, σ x = σ y := by
  constructor
  · intro h
    have hsub : U ⊆ S ∪ M.plane := by
      intro x hx
      exact (restore_eq_iff M S σ τ (hu hx)).mp
        (h x (Finset.mem_union_left _ hx) _ (Finset.mem_union_right _
          (Finset.mem_map.mpr ⟨x, hx, rfl⟩)))
    refine ⟨hsub, fun x hx y hy => ?_⟩
    have he := h x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy)
    rwa [restore_front M S _ _ (hu hx), restore_front M S _ _ (hu hy),
      ite_eq_left (hsub hx), ite_eq_left (hsub hy)] at he
  · rintro ⟨hsub, h⟩ x hx y hy
    have hval (v : V) (hv : v ∈ reflectBoth M U) :
        ∃ z ∈ U, restore M S σ τ v = σ z := by
      rcases Finset.mem_union.mp hv with hv | hv
      · exact ⟨v, hv, by rw [restore_front M S _ _ (hu hv), ite_eq_left (hsub hv)]⟩
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hv
        exact ⟨z, hz, by rw [Equiv.toEmbedding_apply, restore_reflected M S _ _ (hu hz),
          ite_eq_left (hsub hz)]⟩
    obtain ⟨u, hu, heu⟩ := hval x hx
    obtain ⟨v, hv, hev⟩ := hval y hy
    exact heu.trans ((h u hu v hv).trans hev.symm)

/-- Wiring both reflected copies of each patch forces agreement
on both patches and wires the corresponding agreement spins. -/
theorem restore_wired {U W : Finset V} (hu : U ⊆ M.front) (hw : W ⊆ M.front)
    (S : Finset V) (σ τ : V → Bool) :
    fkWired (reflectBoth M U) (reflectBoth M W) (restore M S σ τ) ↔
      U ∪ W ⊆ S ∪ M.plane ∧ fkWired U W σ := by
  rw [fkWired, restore_constant M hu, restore_constant M hw, Finset.union_subset_iff, fkWired]
  tauto

end UniqueCFT.Mirror
end
