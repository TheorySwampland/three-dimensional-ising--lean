module

public import StressTensor.Local.Grid.Mask
public import StressTensor.Unit.Reading
public import StressTensor.Local.Fourier.Unit
import NonzeroQFT.Magnetization

/-! The exterior test is written in the observation coordinates of the
box centered at x. Dividing by the signal strength undoes the original
lattice whitening exactly. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Remote

open MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rawMagnetization_apply_eq_tsum)
open scoped RealInnerProductSpace

variable (ν : CriticalState) (z : ℝ → NormalizationFactor) (f : RealTest)
    (R : ℝ) (x : Site) (s L : ℕ)

def sensor : Affine.Space (Grid.Box s L) :=
  WithLp.toLp 2 fun i : ↥(Grid.Box s L) =>
    (z R⁻¹ : ℝ) * (R⁻¹)^3 * f (latticePoint R⁻¹ (i.val + x)) / UniqueCFT.Sharp.amplitude ν s

theorem sensor_apply (i : ↥(Grid.Box s L)) :
    sensor ν z f R x s L i =
      (z R⁻¹ : ℝ) * (R⁻¹)^3 * f (latticePoint R⁻¹ (i.val + x)) / Affine.strength ν s i.val :=
  rfl

variable {f R x s L}

theorem sensor_signal (hR : 0 < R) (hs : 0 < s)
    (hf : ∀ i, i ∉ Grid.Box s L → f (latticePoint R⁻¹ (i + x)) = 0)
    (σ : SpinConfiguration) :
    ⟪sensor ν z f R x s L, Affine.rawSignal (Grid.Box s L) (Affine.strength ν s) σ⟫ =
      (z R⁻¹ : ℝ) * rawMagnetization R⁻¹ (fun i => σ (i - x)) f := by
  have hmag : rawMagnetization R⁻¹ (fun i => σ (i - x)) f =
      ∑' i : Site, (R⁻¹)^3 * spinValue (fun i => σ (i - x)) i * f (latticePoint R⁻¹ i) :=
    rawMagnetization_apply_eq_tsum (inv_pos.mpr hR) _ _
  rw [hmag, ← (Equiv.addRight x).tsum_eq
    (fun i => (R⁻¹)^3 * spinValue (fun i => σ (i - x)) i * f (latticePoint R⁻¹ i))]
  simp only [Equiv.coe_addRight, spinValue, add_sub_cancel_right]
  rw [tsum_eq_sum (s := Grid.Box s L) (fun i hi => by rw [hf i hi, mul_zero]),
    PiLp.inner_apply, ← Finset.sum_coe_sort (Grid.Box s L), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.inner_apply, sensor_apply, Affine.rawSignal, WithLp.ofLp_toLp, spinValue]
  have hi := (Affine.strength_pos ν s hs i.val).ne'
  field_simp

end StressTensor.Local.Remote
end
