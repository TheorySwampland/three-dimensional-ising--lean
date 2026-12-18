module

public import StressTensor.Affine.Edge.Mask
public import NonGaussianQFT.Grid.Basic
import IsingI.Harnack.Cut

/-! No symmetry assumption on the center of the observation cube.
The displacement center may be anywhere inside it. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Edge

open Filter QFTModel.Ising3D Exchange Translation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open UniqueCFT.Overlap (varianceScale)
open IsingI.Harnack (radius_triangle)

theorem geometry_translate : ∀ᶠ t : ℕ in atTop,
    ∀ {M : ℝ} {r n u v : ℕ} {y o p x z : Site} {b : Site → ℝ}
      {S : Finset ↥(translate y (box r))} {ν : CriticalState} {d : ℝ},
      1 ≤ M → M ≤ (t:ℝ)^exponent → t ≤ 2*r+1 → 2*(r:ℝ)+1 ≤ M*t →
      latticeRadius (y-o) ≤ r → t ≤ 3*n → t ≤ 3*u → t ≤ 3*v →
      OnCoarseGrid (translate y (box r)) n p b →
      GridMask (translate y (box r)) u x v z S →
      0 ≤ d → (∀ i, b i ^ 2 ≤ d / varianceScale ν t) →
      ∀ e : Fin 3, Geometry ν d 3 t (8*M) (translate y (box r)) o b S e := by
  filter_upwards [geometry] with t h
  intro M r n u v y o p x z b S ν d hm hM ht hr ho hn hu hv hb hS hd hsig e
  refine h hm hM ht (by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    using hr) (region_translate r y) ?_ hn hu hv hb hS hd hsig e
  intro i hi
  have hi' : latticeRadius (i-y) ≤ r := mem_box_iff_latticeRadius_le.mp (mem_translate.mp hi)
  have ht' : latticeRadius (i-o) ≤ 2*r+1 := by
    have := radius_triangle i y o
    omega
  exact le_trans (by exact_mod_cast ht') hr

end StressTensor.Affine.Edge
end
