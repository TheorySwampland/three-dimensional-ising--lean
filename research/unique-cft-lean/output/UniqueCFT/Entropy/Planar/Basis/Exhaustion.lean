module

public import UniqueCFT.Entropy.Planar.Basis.Definition

/-!
# Countable detection of a full corner

Choose a dense sequence of vectors in the set of all y Q v. Keeping
one multiplier y for each vector is enough to detect every left
annihilator. The algebra itself need not be norm separable.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open Set TopologicalSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] {S : VonNeumannAlgebra H} {Q : Op H}

/-- Fullness of a corner can be tested against a fixed sequence of
multipliers, chosen independently of the operator to be tested. -/
theorem FullCorner.sequence (hf : FullCorner Q S) :
    ∃ y : ℕ → Op H, (∀ i, y i ∈ S) ∧
      ∀ x : Op H, x ∈ S → (∀ i, x * y i * Q = 0) → x = 0 := by
  let F (t : S × H) := t.1.val (Q t.2)
  have : Nonempty ↥(range F) := ⟨⟨F (0, 0), (0, 0), rfl⟩⟩
  obtain ⟨w, hw⟩ := exists_dense_seq ↥(range F)
  choose t ht using fun i => (w i).property
  refine ⟨fun i => (t i).1.val, fun i => (t i).1.property, ?_⟩
  intro x hx h
  have he : (fun v : ↥(range F) => x v.val) = fun _ => (0 : H) := by
    apply hw.equalizer (x.continuous.comp continuous_subtypeVal) continuous_const
    funext i
    change x (w i).val = 0
    rw [← ht]
    exact DFunLike.congr_fun (h i) (t i).2
  apply hf x hx
  intro y hy
  apply ContinuousLinearMap.ext
  intro v
  exact congrFun he ⟨y (Q v), (⟨y, hy⟩, v), rfl⟩

end UniqueCFT.Entropy.Planar

end
