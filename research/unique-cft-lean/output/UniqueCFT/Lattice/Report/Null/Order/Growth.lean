module

public import UniqueCFT.Lattice.Report.Null.Order.Matrix

/-! A coordinate of any controlled family grows by a polynomial
of fixed degree. Its leading constant may depend on the input. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Truncation

open scoped Classical TensorProduct

variable {A Y X : Type} [CommRing A] [Algebra ℝ A] {ι : Type*}

def Grows (F : X → ℕ → ↥(localized Y)) : Prop :=
  ∀ p : ℕ, ∃ L : ℕ, ∀ x : X, ∃ C : ℝ, 0 ≤ C ∧ ∀ j, gauge p (F x j) ≤ C * cost j ^ L

namespace Grows

variable {F G : X → ℕ → ↥(localized Y)}

theorem add (hf : Grows F) (hg : Grows G) : Grows (fun x j => F x j + G x j) := by
  intro p
  obtain ⟨d,hd⟩ := hf p
  obtain ⟨t,ht⟩ := hg p
  refine ⟨max d t,fun x => ?_⟩
  obtain ⟨C,hC,h⟩ := hd x
  obtain ⟨D,hD,h'⟩ := ht x
  refine ⟨C+D,add_nonneg hC hD,fun j => ?_⟩
  rw [add_mul]
  exact (map_add_le_add _ _ _).trans (add_le_add
    ((h j).trans (mul_le_mul_of_nonneg_left (cost_mono (le_max_left _ _) j) hC))
    ((h' j).trans (mul_le_mul_of_nonneg_left (cost_mono (le_max_right _ _) j) hD)))

theorem sum (s : Finset ι) (F : ι → X → ℕ → ↥(localized Y)) (h : ∀ i, Grows (F i)) :
    Grows (fun x j => ∑ i ∈ s, F i x j) := by
  induction s using Finset.induction with
  | empty => exact fun _ => ⟨0,fun _ => ⟨0,le_rfl,fun _ => by simp⟩⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem entry {U : ℕ → Module.End ℝ ↥(localized Y)} (h : Control U)
    (g : X → ↥(localized Y)) : Grows (fun x j => U j (g x)) := by
  intro p
  obtain ⟨d,C,hC,hh⟩ := h p
  refine ⟨d,fun x => ⟨C * gauge d (g x),mul_nonneg hC (apply_nonneg _ _),fun j => ?_⟩⟩
  exact (hh _ _).trans_eq (mul_right_comm _ _ _)

end Grows

variable [FiniteDimensional ℝ A] {P : ℕ → Module.End A (Bundle A Y)}

theorem MatrixControl.grows (h : MatrixControl P) (l : A →ₗ[ℝ] ℝ) :
    Grows (fun x j => coefficient l (P j x)) := by
  let b := Module.finBasis ℝ A
  let F := fun i (x : Bundle A Y) j =>
    coefficient l (P j (b i ⊗ₜ[ℝ] coefficient (b.coord i) x))
  have hg (i) : Grows (F i) := Grows.entry (h l (b i)) (coefficient (b.coord i))
  have hs := Grows.sum Finset.univ F hg
  simp only [F,←map_sum,reassemble] at hs
  exact hs

end UniqueCFT.Report.Null.Truncation
end
