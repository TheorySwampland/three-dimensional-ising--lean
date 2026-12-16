module

public import UniqueCFT.Geometry.LoopTransfer
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The angular integral in the original loop balance has length π/8.
Passing to normalized angular averages accounts for the factor 2π and
produces exactly the potential on the pair (R+2r,R). -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Filter MeasureTheory Real
open scoped Topology

/-- Length of the loop-angle interval. -/
def angleWidth : ℝ := π / 8

theorem angleWidth_pos : 0 < angleWidth := div_pos pi_pos (by norm_num)

/-- Average on the prescribed quarter-sector of the moving loop. -/
def angleAverage (f : ℝ → ℝ) : ℝ :=
  angleWidth⁻¹ * ∫ ψ in (3 * angleWidth)..(4 * angleWidth), f ψ

theorem angleAverage_sub_const (f : ℝ → ℝ) (b : ℝ)
    (hf : IntervalIntegrable f volume (3 * angleWidth) (4 * angleWidth)) :
    angleAverage (fun ψ => f ψ - b) = angleAverage f - b := by
  rw [angleAverage, intervalIntegral.integral_sub hf intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, angleAverage]
  have h := angleWidth_pos.ne'
  field_simp
  ring

/-- Untested terms of the original loop, including the changing upper and
lower contacts. The two reference terms are the readings I, before
multiplication by the sums of radii. -/
structure LoopMeasurement where
  R : ℝ
  r : ℝ
  bulk : ℝ
  upper : ℝ → ℝ
  lower : ℝ → ℝ
  int_upper : IntervalIntegrable upper volume (3 * angleWidth) (4 * angleWidth)
  int_lower : IntervalIntegrable lower volume (3 * angleWidth) (4 * angleWidth)
  inner : ℝ
  outer : ℝ
  pressure : ℝ
  bR : ℝ
  bx : ℝ
  J : ℝ
  P : ℝ

namespace LoopMeasurement

/-- Reduction at x = R + 2r with auxiliary radius R. -/
def read (u : LoopMeasurement) : LoopReading :=
  let d := u.R + u.r
  { bulk := d * u.bulk
    upper := d * angleAverage u.upper
    lower := d * angleAverage u.lower
    inner := d * u.inner
    outer := 2 * d * u.outer
    pressure := d * u.pressure
    base := u.bR + u.bx
    transfer := u.J - u.P }

/-- Unnormalized angular balance (94) before introducing the two repairs. -/
def Balanced (u : LoopMeasurement) : Prop :=
  u.bR + u.bx = u.J - u.P + 4 * π * (u.R + u.r) * u.bulk -
    16 * ∫ ψ in (3 * angleWidth)..(4 * angleWidth), (u.R + u.r) * (u.upper ψ + u.lower ψ)

/-- The coefficient 16 on an interval of length π/8 gives precisely 2π. -/
theorem balance_zero {u : LoopMeasurement} (h : u.Balanced) : u.read.balance = 0 := by
  unfold Balanced at h
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add u.int_upper u.int_lower] at h
  simp only [LoopReading.balance, read, angleAverage, h]
  have hπ := pi_pos.ne'
  unfold angleWidth
  field_simp
  ring

/-- The top error is the averaged sine replacement error on the same
active side as the bottom contact. -/
theorem top_eq (u : LoopMeasurement) :
    u.read.top = (u.R + u.r) * angleAverage (fun ψ => u.upper ψ - u.bulk - u.inner) := by
  rw [angleAverage_sub_const _ _ (u.int_upper.sub intervalIntegrable_const),
    angleAverage_sub_const _ _ u.int_upper]
  simp only [LoopReading.top, read]
  ring

/-- Half of the reduced endpoint is the unsmoothed potential at the
physical radii (R + 2r, R). -/
theorem half_potential (u : LoopMeasurement) :
    u.read.potential / 2 =
      (u.bR + u.bx) / 2 + π * (u.R + 2 * u.r + u.R) * u.outer := by
  simp only [LoopReading.potential, read]
  ring

variable {Ω ι : Type*} [MeasurableSpace Ω] {l : Filter ι} {μ : ι → Measure Ω}
    {u : ι → Ω → LoopMeasurement}

theorem balance_error (h : ∀ᶠ i in l, ∀ᵐ p ∂μ i, (u i p).Balanced) :
    TestedError l μ (fun i p => (u i p).read.balance) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with i hi
  rw [integral_congr_ae (hi.mono fun _ hp => balance_zero hp), integral_zero]

theorem top_error (h : TestedError l μ
    (fun i p => ((u i p).R + (u i p).r) *
      angleAverage (fun ψ => (u i p).upper ψ - (u i p).bulk - (u i p).inner))) :
    TestedError l μ (fun i p => (u i p).read.top) := by
  simp only [top_eq]
  exact h

end LoopMeasurement
end UniqueCFT.Geometry
end
