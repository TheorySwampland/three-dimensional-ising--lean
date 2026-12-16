module

public import UniqueCFT.Lattice.PlaneEntropy
public import UniqueCFT.Lattice.PlaneMixing

/-!
# From the actual cubic boxes to the critical plane state

These limits use all spins in each finite time slice. In the exterior
information identity only the two nested regions and the intervening
annulus remain fixed. Purity is used solely on the finite boxes.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Filter QFTModel.Ising3D
open scoped Topology

variable (ν : CriticalState)

theorem tendsto_planeBoxDensity (s : Finset PlaneSite) :
    Tendsto (fun n => reduction (planeBoxLaw n) s (planeBox n \ s))
      atTop (𝓝 (planeDensity ν s)) :=
  (planeBoxLaw_exteriorMixing ν).tendsto_reduction (planeBoxLaw_converges ν) tendsto_planeBox s

theorem tendsto_planeBoxEntropy (s : Finset PlaneSite) :
    Tendsto (fun n => finiteEntropy (planeBoxLaw n) (planeBox n) s)
      atTop (𝓝 (planeEntropy ν s)) :=
  (planeBoxLaw_exteriorMixing ν).tendsto_finiteEntropy (planeBoxLaw_converges ν)
    tendsto_planeBox s

theorem tendsto_planeBoxCmi (s t u : Finset PlaneSite) :
    Tendsto (fun n => cmi (finiteEntropy (planeBoxLaw n) (planeBox n)) s t u)
      atTop (𝓝 (cmi (planeEntropy ν) s t u)) :=
  (((tendsto_planeBoxEntropy ν (s ∪ t)).add
    (tendsto_planeBoxEntropy ν (t ∪ u))).sub (tendsto_planeBoxEntropy ν t)).sub
    (tendsto_planeBoxEntropy ν (s ∪ t ∪ u))

variable {s t : Finset PlaneSite}

theorem tendsto_planeBoxExterior (hst : s ⊆ t) :
    Tendsto (fun n => cmi (finiteEntropy (planeBoxLaw n) (planeBox n))
      s ∅ (planeBox n \ t)) atTop
      (𝓝 (planeEntropy ν s + planeEntropy ν t - planeEntropy ν (t \ s))) :=
  tendsto_exterior_of_finiteEntropy (planeLaw ν) planeBoxLaw planeBox tendsto_planeBox hst
    (tendsto_planeBoxEntropy ν)

/-- Transfer a finite-volume exterior estimate to the entropy cost of the annulus. -/
theorem planeEntropy_exterior_le (hst : s ⊆ t) {C : ℝ}
    (h : ∀ᶠ n in atTop, cmi (finiteEntropy (planeBoxLaw n) (planeBox n))
      s ∅ (planeBox n \ t) ≤ C) :
    planeEntropy ν s + planeEntropy ν t - planeEntropy ν (t \ s) ≤ C :=
  le_of_tendsto (tendsto_planeBoxExterior ν hst) h

theorem planeEntropy_le_of_exterior (hst : s ⊆ t) {C : ℝ}
    (h : ∀ᶠ n in atTop, cmi (finiteEntropy (planeBoxLaw n) (planeBox n))
      s ∅ (planeBox n \ t) ≤ C) :
    planeEntropy ν s ≤ C / 2 + (t \ s).card * Real.log 2 :=
  regionEntropy_le_of_exterior (planeLaw ν) hst (planeEntropy_exterior_le ν hst h)

end UniqueCFT
end
