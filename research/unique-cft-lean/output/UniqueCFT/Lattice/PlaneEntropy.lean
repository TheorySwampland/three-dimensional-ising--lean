module

public import UniqueCFT.Lattice.Plane
public import UniqueCFT.Entropy.Plane

/-!
# Entropy on the zero-time Ising lattice

The entropy profile is obtained directly from the critical free state.
All finite regions are treated simultaneously, with no choice of exhaustion.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy QFTModel.Ising3D

variable (ν : CriticalState)

/-- Entropy of the local matrix algebra on a finite set of spatial spins. -/
def planeEntropy (s : Finset PlaneSite) : ℝ := entropy (planeDensity ν s)

theorem planeEntropy_nonneg (s : Finset PlaneSite) : 0 ≤ planeEntropy ν s :=
  regionEntropy_nonneg (planeLaw ν) s

theorem planeEntropy_le (s : Finset PlaneSite) : planeEntropy ν s ≤ s.card * Real.log 2 :=
  regionEntropy_le (planeLaw ν) s

@[simp] theorem planeEntropy_empty : planeEntropy ν ∅ = 0 :=
  regionEntropy_empty (planeLaw ν)

theorem planeEntropy_translation : TranslationInvariant (planeEntropy ν) :=
  regionEntropy_translation (planeLaw ν) (planeLaw_translation ν)

theorem planeEntropy_siteBound : SiteBound (planeEntropy ν) (Real.log 2) :=
  regionEntropy_siteBound (planeLaw ν)

theorem planeEntropy_submodular : Submodular (planeEntropy ν) :=
  regionEntropy_submodular (planeLaw ν)

end UniqueCFT
end
