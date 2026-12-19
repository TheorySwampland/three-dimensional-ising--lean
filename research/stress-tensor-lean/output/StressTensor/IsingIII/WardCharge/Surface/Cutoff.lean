module

public import StressTensor.IsingIII.WardCharge.Surface.Geometry
public import StressTensor.IsingIII.WardCharge.Surface.Profile.Basic
import StressTensor.IsingIII.WardCharge.Surface.Cutoff.Radius

/-! The compact radial transition for the sphere of radius r around o.
The derivative on every positive ray points along the outward unit normal,
with scalar coefficient given by the derivative of the profile. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Surface

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

/-- Realize a shrinking spherical layer by one compact Schwartz test. -/
theorem radial_cutoff (o : Point 2) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (he : ε < r) :
    ∃ χ : RealTest, HasCompactSupport (χ : Point 2 → ℝ) ∧
      (∀ u, χ u = edge r ε (radius (u - o))) ∧
      ∀ t : ℝ, 0 < t → ∀ w : Direction, ∀ i : Fin 3,
        partialTest i χ (point o t w) = deriv (edge r ε) t * normal w i := by
  have _ := hr
  obtain ⟨χ,hc,hχ,hd⟩ := radial_test o (edge_smooth r ε) (sub_pos.mpr he)
    (fun _ ht => edge_left hε ht) (b := r + ε) (fun _ ht => edge_right hε ht)
  refine ⟨χ,hc,hχ,fun t ht w i => ?_⟩
  have hn : point o t w ≠ o := by
    intro heq
    have h := point_radius o ht w
    rw [heq, sub_self] at h
    exact ht.ne' (by simpa [radius] using h.symm)
  rw [hd _ hn i, point_radius o ht w, point, Pi.add_apply, add_sub_cancel_left,
    Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ ht.ne']

end StressTensor.IsingIII.WardCharge.Surface
end
