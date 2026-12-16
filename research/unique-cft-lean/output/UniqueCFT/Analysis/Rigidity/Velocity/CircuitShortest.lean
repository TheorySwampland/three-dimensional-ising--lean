module

public import UniqueCFT.Analysis.Rigidity.Velocity.AngularFamily
import Mathlib.Data.Finset.Max

/-! A shortest positive chord touching each image point. Indexing
the choice by the point keeps it constant across a collapsed gap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E]

def Shortest (p : ℕ → E) (G : Finset (ℕ × ℕ)) (f : ℕ → ℕ × ℕ) : Prop :=
  (∀ q ∈ G, 0 < ‖chord p q‖ → ∀ i, i = q.1 ∨ i = q.2 →
    f i ∈ G ∧ 0 < ‖chord p (f i)‖ ∧ ‖chord p (f i)‖ ≤ ‖chord p q‖) ∧
  ∀ q ∈ G, ‖chord p q‖ = 0 → f q.1 = f q.2

theorem exists_shortest (p : ℕ → E) (G : Finset (ℕ × ℕ)) :
    ∃ f, Shortest p G f := by
  let S := fun x => G.filter fun q => 0 < ‖chord p q‖ ∧ (x = p q.1 ∨ x = p q.2)
  have h (x : E) : ∃ e : ℕ × ℕ, ∀ q ∈ S x,
      e ∈ G ∧ 0 < ‖chord p e‖ ∧ ‖chord p e‖ ≤ ‖chord p q‖ := by
    rcases (S x).eq_empty_or_nonempty with he|he
    · exact ⟨(0,0),fun q hq => by simp [he] at hq⟩
    obtain ⟨e,he,hle⟩ := exists_min_image (S x) (fun q => ‖chord p q‖) he
    obtain ⟨hm,hp,_⟩ := mem_filter.mp he
    exact ⟨e,fun q hq => ⟨hm,hp,hle q hq⟩⟩
  choose f hf using h
  refine ⟨fun i => f (p i),?_,?_⟩
  · intro q hq hp i hi
    exact hf (p i) q (mem_filter.mpr ⟨hq,hp,hi.imp (congrArg p) (congrArg p)⟩)
  intro q _ hq
  exact congrArg f (sub_eq_zero.mp (norm_eq_zero.mp hq)).symm

end UniqueCFT.Rigidity.Velocity.Circuit
end
