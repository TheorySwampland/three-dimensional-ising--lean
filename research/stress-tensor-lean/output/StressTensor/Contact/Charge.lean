module

public import UniqueCFT.Lattice.Report.Response.Limit
public import UniqueCFT.Lattice.Report.Spatial.CubeSpin
import NonzeroQFT.AtlasUpperCubeGeometry

/-! A remote spin detects the magnetic coefficient on local observations.
The normalized response has a direction-independent limit, so the coefficient
inherits all signed permutation symmetries of the lattice. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open Filter MeasureTheory UniqueCFT.Mixing UniqueCFT.Report.Response
open UniqueCFT.Report.Spatial (Cube)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Topology

variable {ν : CriticalState} {L : Functional} {K : ℝ}
    {S : Finset Site} {F : SpinConfiguration → ℝ}

theorem site_zero (a : Cube) : a.site 0 = 0 := by
  funext i
  simp [Cube.site_apply, Cube.sign]

theorem cube_radius (a : Cube) (x : Site) : latticeRadius (a.site x) = latticeRadius x := by
  have h (n : ℕ) : latticeRadius (a.site x) ≤ n ↔ latticeRadius x ≤ n := by
    rw [← mem_box_iff_latticeRadius_le, ← mem_box_iff_latticeRadius_le]
    exact a.mem_box n x
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

theorem correlation_cube (ν : CriticalState) (a : Cube) (x : Site) :
    spinCorrelation ν (a.site x) = spinCorrelation ν x := by
  have h := a.spin ν ((spin_local 0).product (spin_local x))
  change (∫ σ, spinValue σ (a.site 0) * spinValue σ (a.site x) ∂ν.val.toMeasure) =
    spinCorrelation ν x at h
  rw [site_zero] at h
  exact h

theorem ratio_cube (ν : CriticalState) (a : Cube) (hf : SpinLocal S F) (y : Site) :
    ratio ν (a.site y) (fun σ => F (σ ∘ a.site)) = ratio ν y F := by
  rw [ratio, ratio, correlation_cube]
  exact congrArg (· / spinCorrelation ν y) (a.spin ν (hf.product (spin_local y)))

/-- The same limiting functional works after every signed permutation. -/
theorem charge_cube (hL : Magnetic ν L K) (hd : SignedDeterminant ν)
    (a : Cube) (hf : SpinLocal S F) : L (fun σ => F (σ ∘ a.site)) = L F := by
  obtain ⟨u, hu, ht⟩ := hL.cluster
  have hloc : SpinLocal (S.image a.site) (fun σ => F (σ ∘ a.site)) :=
    fun _ _ h => hf _ _ fun i hi => h _ (Finset.mem_image_of_mem a.site hi)
  have hh : Tendsto (fun y => latticeRadius (a.site y)) u atTop := by
    simpa only [cube_radius] using hu
  exact tendsto_nhds_unique (hL.tendsto hd hloc (z := a.site) hh)
    ((ht _ _ hf).congr fun y => (ratio_cube ν a hf y).symm)

/-- Any local reading odd under one of the point-group actions has zero charge. -/
theorem charge_zero_of_odd (hL : Magnetic ν L K) (hd : SignedDeterminant ν)
    (a : Cube) (hf : SpinLocal S F) (ho : ∀ σ, F (σ ∘ a.site) = -F σ) :
    L F = 0 := by
  have h := charge_cube hL hd a hf
  rw [show (fun σ => F (σ ∘ a.site)) = -F from funext ho, map_neg] at h
  exact eq_zero_of_neg_eq h

end StressTensor.Contact
end
