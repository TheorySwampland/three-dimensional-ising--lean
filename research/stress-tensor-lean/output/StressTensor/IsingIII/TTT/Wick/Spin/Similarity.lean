module

public import StressTensor.IsingIII.TTT.Wick.Spin.Base
public import StressTensor.IsingIII.TTT.Wick.Spin.Edge
public import StressTensor.IsingIII.TTT.Wick.Spin.Path

/-! Spinor edge laws for reflections, translations, dilations and inversion.
Local differentiation uses only separated points. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick.Spin

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick
open UniqueCFT Filter
open scoped Topology

theorem line_affine (n : Point 2) {r : ℝ} (hr : 0 < r) (v : Point 2) {x y : Point 2}
    (hxy : x ≠ y) :
    line (r • (inversionMatrix n).mulVec x + v) (r • (inversionMatrix n).mulVec y + v) =
      (((τ n * r ^ 2)⁻¹ : ℝ) : ℂ) • pull (affine n r) (affine n r) (line x y) := by
  refine line_transform (φ := fun z => r • (inversionMatrix n).mulVec z + v)
    (D := fun _ => affine n r) hxy ((Primary.move_injective (affine_orthogonal n) v hr).ne hxy)
    (Eventually.of_forall (path_affine n hr v)) (path_affine n hr v y) ?_ ?_
  · have hQ : Continuous (inversionMatrix n).mulVec :=
      (inversionMatrix n).toLin'.toContinuousLinearMap.continuous
    exact (((continuous_const (y := r)).smul hQ).add (continuous_const (y := v))).continuousAt
  · filter_upwards [eventually_ne_nhds hxy] with u hu
    filter_upwards [eventually_ne_nhds hu.symm] with w hw
    exact base_affine n hr v hw.symm

theorem line_kelvin {x y : Point 2} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    line (Kelvin.inv x) (Kelvin.inv y) =
      ((-1 : ℝ) : ℂ) • pull (kelvin x) (kelvin y) (line x y) := by
  refine line_transform (φ := Kelvin.inv) (D := kelvin) hxy (Kelvin.inv_bijective.1.ne hxy)
    ?_ (path_kelvin hy) (Kelvin.inv_smooth hx).continuousAt ?_
  · exact (eventually_ne_nhds hx).mono fun _ hu => path_kelvin hu
  · filter_upwards [eventually_ne_nhds hx, eventually_ne_nhds hxy] with u hu huy
    filter_upwards [eventually_ne_nhds hy, eventually_ne_nhds huy.symm] with w hw hwu
    exact base_kelvin hu hw hwu.symm

end StressTensor.IsingIII.TTT.Wick.Spin
end
