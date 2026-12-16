module

public import UniqueCFT.Entropy.Notch.Seam
public import UniqueCFT.Lattice.Planar.Dual
public import UniqueCFT.Lattice.Planar.Cover
public import UniqueCFT.Lattice.Planar.Physical

/-! The actual magnetic plane satisfies bounded-region duality with
an arbitrarily small enlargement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open MeasureTheory Set Metric Coupling Narrow Geometry.Wedge PulseWord.Algebra
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : Space globalGerm μ.toMeasure ≃ₗᵢ[ℂ] H)

include hμ in
theorem notch_outer : Notch.Outer (represent e ∘ D.openNet) := by
  intro A B hb ho hn hs
  rw [Function.comp_apply,Function.comp_apply,D.openNet_eq ho,
    D.openNet_eq isClosed_closure.isOpen_compl,represent_commutant]
  obtain ⟨u,hu,hi⟩ := Patch.covers_compact ho hn hs hb.isCompact_closure
  exact represent_mono e ((D.dual (ν := ν) hμ u hi).trans (D.system.stage_le hu))

end UniqueCFT.Entropy.Planar.Records
end
