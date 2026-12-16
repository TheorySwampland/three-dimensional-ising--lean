module

public import UniqueCFT.Lattice.Report.Arc.Far.ExteriorWeight
public import UniqueCFT.Lattice.Report.Arc.Taper
public import UniqueCFT.Analysis.Rigidity.Profile.Grid
public import UniqueCFT.Analysis.Rigidity.Profile.Cutoff

/-! The discrete complement of the inner windows is the same
exterior multiplier as in the regularized spatial integral. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type} {ι : Type*}

namespace Far

open Rigidity.Profile (Grid site realPoint placeGrid realPoint_site site_placeGrid base_pos)

variable [Fintype ι] {b : ℕ}

theorem exterior_grid (hb : 2 ≤ b) (k j : ℕ)
    (y : Grid (ι × Fin 3)) (z : Site) :
    exterior (taper hb j 0) (placeGrid y) z =
      Rigidity.Profile.exterior Rigidity.Profile.radialCut (site b k y)
        ((b:ℝ)^j / (b:ℝ)^k) (site b k z) := by
  rw [exterior,Rigidity.Profile.exterior]
  refine congrArg (1 - ·) (Finset.sum_congr rfl fun i _ => ?_)
  have he : realPoint (z - placeGrid y i) = realPoint z - realPoint (placeGrid y i) := by
    ext a
    simp [realPoint]
  rw [taper_apply,add_zero,he,realPoint_site hb k z,realPoint_site hb k (placeGrid y i),
    site_placeGrid,←smul_sub,smul_smul,inv_div,div_eq_mul_inv,mul_comm]

end Far

end UniqueCFT.Report.Arc
end
