module

public import UniqueCFT.Entropy.Loop.Fillet.Cesaro
public import UniqueCFT.Lattice.Half.Bound

/-! At every fixed platform height range the physical critical state
admits arbitrarily distant simultaneous rectangle edges with a small
cost of shifting the distant endpoint. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Filter Set MeasureTheory TwoSided


open QFTModel.Ising3D

theorem plane_platform_cesaro (ν : CriticalState) {R D ε : ℝ}
    (hR : 0 < R) (hD : 0 < D) (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ M : ℝ, ∃ l q h : ℝ, max M T < l ∧ max M T < q ∧
      max M T < h ∧ D < h ∧
      (∫ y in Ioc 0 D, ∫ x in Ioc (-l) (-T),
        P (planeEntropy ν) (l-R) (q+R) h y (x+R) - P (planeEntropy ν) l q h y x) ≤ ε := by
  obtain ⟨_,hK,hh⟩ := planeHalfBound ν
  exact platform_cesaro (planeEntropy_submodular ν) (planeEntropy_siteBound ν)
    (planeExteriorDecay ν) hK hh hR hD he

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
