module

public import UniqueCFT.Lattice.Reserve.Family
import UniqueCFT.Lattice.PlaneTrace.Germ

/-! Every planar update region with nonempty interior admits arbitrarily many disjoint
local events that retain positive probability given its exterior germ. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

theorem exists_reserve {ν : CriticalState} {p : NormalizationTest}
    {a : ℕ → ℝ} {μ : FieldLaw} (hμ : IsSubsequentialScalingLimit ν p a μ)
    {V U : Set ℂ} (hUV : U ⊆ V) (hU : (interior U).Nonempty) (n : ℕ) :
    ∃ s : Fin n → Set TemperedField, (∀ i, MeasurableSet[localGerm V] (s i)) ∧
      (∀ i j, i ≠ j → Disjoint (s i) (s j)) ∧
      ∀ i t, MeasurableSet[localGerm Uᶜ] t → μ.toMeasure (t ∩ s i) = 0 → μ.toMeasure t = 0 :=
  exists_reserve_of_nontrivial hμ (localGerm_nontrivial hμ) hUV hU n

end UniqueCFT.Coupling

end
