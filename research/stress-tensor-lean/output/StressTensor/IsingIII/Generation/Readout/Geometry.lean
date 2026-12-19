module

public import StressTensor.IsingIII.RealTime.Reflection
public import StressTensor.Measurement.Triple.Signal
public import UniqueCFT.Conformal.Domain.TraceFrame
import StressTensor.Sampling
import StressTensor.Template
import UniqueCFT.Conformal.Kelvin.Test
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The Euclidean time-time stress entry at any nonzero height above
the spatial midpoint detects a pair of distinct magnetic points. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Readout

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join)
open scoped Topology InnerProductSpace
open RealTime (component)

variable {X Y : Place} {t Δ : ℝ} {K : MixedKernel}

/-- The spatial center of the two magnetic probes. -/
def center (X Y : Place) : Place := (1 / 2 : ℝ) • (X + Y)

theorem plane_ne (hXY : X ≠ Y) : join 0 X ≠ join 0 Y := by
  intro he
  apply hXY
  simpa only [foot_join] using congrArg foot he

theorem raised_ne (ht : t ≠ 0) (Z X : Place) : join t Z ≠ join 0 X := by
  intro he
  apply ht
  simpa only [join_zero] using congrFun he 0

theorem equidistant (t : ℝ) (X Y : Place) :
    radius (join 0 X - join t (center X Y)) =
      radius (join 0 Y - join t (center X Y)) := by
  unfold radius
  apply congrArg Real.sqrt
  refine Finset.sum_congr rfl fun i _ => ?_
  cases i using Fin.cases
  · simp
  · simp only [Pi.sub_apply, join_succ, center, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    ring

/-- The time component of the difference of the two Kelvin images
vanishes, leaving exactly the trace subtraction. -/
theorem time_component (t : ℝ) (X Y : Place) :
    contract (component 0 0) (threePointTensor (join t (center X Y)) (join 0 X) (join 0 Y)) =
      -(1 / 3 : ℝ) := by
  let q := join t (center X Y)
  let V := Kelvin.inv (join 0 X - q) - Kelvin.inv (join 0 Y - q)
  have hz : V 0 = 0 := by
    simp only [V, Kelvin.inv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, q,
      equidistant t X Y, join_zero, sub_self]
  change contract (Matrix.single 0 0 1)
    ((radius V ^ 2)⁻¹ • Matrix.vecMulVec V V - (1 / 3 : ℝ) • (1 : Tensor)) = _
  rw [contract_single]
  simp [Matrix.vecMulVec_apply, hz]

theorem signal_pos (h₃ : HasMagneticThreePoint Δ K) (hΔ : 0 < Δ)
    (ht : t ≠ 0) (hXY : X ≠ Y) :
    0 < K 1 2 ![join t (center X Y)] ![join 0 X, join 0 Y] ![component 0 0] := by
  have hx := raised_ne ht (center X Y) X
  have hy := raised_ne ht (center X Y) Y
  have hd := plane_ne hXY
  rw [h₃ _ _ _ hx hy hd, time_component]
  have h₁ := radius_pos_of_ne _ (sub_ne_zero.mpr hx)
  have h₂ := radius_pos_of_ne _ (sub_ne_zero.mpr hy)
  have h₀ := radius_pos_of_ne _ (sub_ne_zero.mpr hd)
  exact mul_pos_of_neg_of_neg
    (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity))
      (div_pos (Real.rpow_pos_of_pos h₀ _) (mul_pos (pow_pos h₁ _) (pow_pos h₂ _))))
    (by norm_num)

theorem signal_continuous (h₃ : HasMagneticThreePoint Δ K) (ht : t ≠ 0) (hXY : X ≠ Y) :
    ContinuousAt (Measurement.probeSignal K (component 0 0))
      (join t (center X Y), ![join 0 X, join 0 Y]) :=
  Measurement.signal_continuous_of_three_point h₃ _
    (separated_triple (raised_ne ht _ _) (raised_ne ht _ _) (plane_ne hXY))

end StressTensor.IsingIII.Generation.Readout
end
