module

public import UniqueCFT.Entropy.Pulse.Mount

/-! Both external arms in the coordinates of the rails. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Wedge Geometry.Pulse PulseWord Set

def arms (R h τ k : ℝ) (l p r : Path) : Set Point :=
  (railFrame R '' (transport h τ k l '' pathArm R h τ k false l)) ∪
    (railFrame R '' (transport h τ k l '' (transport h τ k p '' pathArm R h τ k true r)))

theorem open_arms (R h τ k : ℝ) (l p r : Path) : IsOpen (arms R h τ k l p r) :=
  (isOpen_railFrame R (transport_open _ _ _ _ (isOpen_pathArm _ _ _ _ _ _))).union
    (isOpen_railFrame R (transport_open _ _ _ _
      (transport_open _ _ _ _ (isOpen_pathArm _ _ _ _ _ _))))

end UniqueCFT.Entropy.Pulse.Variation
end
