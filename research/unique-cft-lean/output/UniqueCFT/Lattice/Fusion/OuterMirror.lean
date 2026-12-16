module

public import UniqueCFT.Lattice.Fusion.Leg.Bounds
public import UniqueCFT.Lattice.Fusion.Leg.Mirror
import Mathlib.Tactic.Linarith

/-!
# Uniform control of exterior readings on every selected shell

The mirror bound holds on the even sublattice. A short shell with
relative radius at most one eighth lies entirely in its range.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open Filter Mixing IsingI.BoxHit
open QFTModel.Ising3D (CriticalState NormalizationTest RealTest Site)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

theorem outer_mirror (ν : CriticalState) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ m : ℕ in atTop, ∀ {n D N : ℕ} {C η : ℝ},
      K ≤ C → 0 < η → η ≤ 1/8 → LegBounds ν n m D N C η →
      ∀ (p : NormalizationTest) {g : RealTest}, WindowTest (1/2) 1 g →
        ∀ i : Fin N, ∀ z ∈ evenShell (shellRadius n D i),
          |sinhLeg ν p m g z / Real.sqrt (density ν m) -
            sinhLeg ν p m g 0 / Real.sqrt (density ν m)| ≤ C * η := by
  obtain ⟨b,K,hK,h⟩ := sinhLeg_mirror ν
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop b] with m hm
  intro n D N C η hC hη hu hl p g hg i z hz
  have hs := hl.short i z hz
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hl.outer_pos
  have hr : 8 * latticeRadius z ≤ m := by
    have he := hs.trans (mul_le_mul_of_nonneg_right hu hm'.le)
    exact_mod_cast (show 8 * (latticeRadius z : ℝ) ≤ m by linarith only [he])
  exact (h p hg m hm z (evenShell_even hz) hr).trans
    ((mul_le_mul_of_nonneg_left ((div_le_iff₀ hm').mpr hs)
      (zero_le_one.trans hK)).trans (mul_le_mul_of_nonneg_right hC hη.le))

end UniqueCFT.Fusion
end
