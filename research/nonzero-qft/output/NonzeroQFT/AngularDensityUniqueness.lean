module

public import ConstructiveQFT.OsterwalderSchraderAxiom.ScalarField
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.OpenPos

/-! Pointwise uniqueness of continuous densities away from coincidence diagonals. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom MeasureTheory

/-- The coincidence locus is a finite union of closed equalizer sets. -/
theorem isClosed_coincidenceLocus (d n : ℕ) : IsClosed (coincidenceLocus d n) := by
  let Pair := {p : Fin n × Fin n // p.1 ≠ p.2}
  have hset : coincidenceLocus d n = ⋃ p : Pair,
      {x : Config d n | x p.val.1 = x p.val.2} := by
    ext x
    simp only [coincidenceLocus, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨i, j, hij, h⟩
      exact ⟨⟨(i, j), hij⟩, h⟩
    · rintro ⟨⟨⟨i, j⟩, hij⟩, h⟩
      exact ⟨i, j, hij, h⟩
  rw [hset]
  exact isClosed_iUnion_of_finite fun p =>
    isClosed_eq (continuous_apply p.val.1) (continuous_apply p.val.2)

/-- Configurations with distinct insertion points are the complement of the coincidence locus. -/
theorem setOf_injective_config_eq_compl_coincidenceLocus (d n : ℕ) :
    {x : Config d n | Function.Injective x} = (coincidenceLocus d n)ᶜ := by
  ext x
  change Function.Injective x ↔ ¬ (∃ i j : Fin n, i ≠ j ∧ x i = x j)
  constructor
  · rintro hinj ⟨i, j, hij, h⟩
    exact hij (hinj h)
  · intro h i j hij
    by_contra hne
    exact h ⟨i, j, hne, hij⟩

/-- The set of configurations with distinct insertion points is open. -/
theorem isOpen_setOf_injective_config (d n : ℕ) :
    IsOpen {x : Config d n | Function.Injective x} := by
  rw [setOf_injective_config_eq_compl_coincidenceLocus]
  exact (isClosed_coincidenceLocus d n).isOpen_compl

/-- Continuous representatives of the same density agree at every distinct configuration. -/
theorem eqOn_injective_config_of_ae_eq {d n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f g : Config d n → Y} (hf : ContinuousOn f {x | Function.Injective x})
    (hg : ContinuousOn g {x | Function.Injective x})
    (h : f =ᵐ[volume.restrict {x | Function.Injective x}] g) :
    Set.EqOn f g {x | Function.Injective x} :=
  Measure.eqOn_open_of_ae_eq h (isOpen_setOf_injective_config d n) hf hg

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
