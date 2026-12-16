module

public import UniqueCFT.Lattice.Strip.Window.Whole
public import UniqueCFT.Lattice.Strip.Window.OddsExterior

/-! The conditional density of a genuine local patch on any exhaustion
of the critical plane. The entire chosen realization is used at once,
and the density lives on the time-zero field. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Patch

open StripWindow.Likelihood QFTModel.Ising3D Coupling

variable (u : Patch) {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} (r : UniqueCFT.Transfer.Realization ν p a μ) {V : ℕ → Finset PlaneSite}

abbrev Density (V : ℕ → Finset PlaneSite) :=
  FieldRatio (planeLaw ν) (law μ) globalGerm Prod.fst (sample r)
    (u.coreSites r.limit.1) (u.ringSites r.limit.1) (u.outerSites r.limit.1 V)

theorem field_ratio (hv : StripWindow.Germ.Exhausts a V) : Nonempty (u.Density r V) := by
  obtain ⟨l, hl, hf⟩ := u.outer_far r.limit.1 V
  exact (u.exterior_tests r hv hl (Narrow.Germ.cells u.bounded_core.closure hl)).field
    u.bounded_core.closure hl (.of_forall hf) (u.core_near r.limit.1)

end UniqueCFT.Entropy.Planar.Patch
end
