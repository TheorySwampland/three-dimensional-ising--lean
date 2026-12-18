module

public import StressTensor.Experiment.Scale.Spin
public import StressTensor.Experiment.Scale.Translation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact covariance of the finite physical affine experiment. The
side and the cutoff are unchanged on the lattice, including the tie
case in the choice of an odd side. -/

@[expose] public section
noncomputable section
namespace StressTensor.Experiment.Scale

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal shiftReading)
open StressTensor.Lower.Radial (transport)
open StressTensor.Contact (coarseSide coarseCutoff)
open scoped Topology

variable {m : ℕ} {r a h : ℝ} {f : Fin m → RealTest}
    {S : Finset Site} {F : SpinConfiguration → ℝ}

theorem shift_experiment (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (f : Fin m → RealTest) (F : SpinConfiguration → ℝ) (Δ : ℝ)
    (x o : Site) (ha : 0 < a) (hr : 0 < r) :
    (∫ σ, shiftReading (x+o) F σ * Unit.magnetic z f a⁻¹ σ ∂ν.val.toMeasure) =
      factor z Δ r a ^ m * ∫ σ, shiftReading x F σ *
        Unit.magnetic z (fun i => transport Δ (latticePoint a o) r (f i))
          (a/r)⁻¹ σ ∂ν.val.toMeasure := by
  rw [← integral_translate ν (-o) (fun σ =>
    shiftReading (x+o) F σ * Unit.magnetic z f a⁻¹ σ), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  change shiftReading (-o) (shiftReading (x+o) F) σ *
    shiftReading (-o) (Unit.magnetic z f a⁻¹) σ = _
  have he : shiftReading (-o) (shiftReading (x+o) F) σ = shiftReading x F σ := by
    simp only [shiftReading, ← add_assoc, add_neg_cancel_right]
  rw [he, shift_magnetic z f Δ o ha hr, mul_left_comm]

theorem shift_pair (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (_hf : IsCompactFamily f) (_hF : SpinLocal S F) (Δ : ℝ)
    (x o : Site) (ha : 0 < a) (hr : 0 < r) :
    (∫ σ, shiftReading (x+o) F σ * Unit.magnetic z f a⁻¹ σ ∂ν.val.toMeasure) =
      factor z Δ r a ^ m * ∫ σ, shiftReading x F σ *
        Unit.magnetic z (fun i => transport Δ (latticePoint a o) r (f i))
          (a/r)⁻¹ σ ∂ν.val.toMeasure :=
  shift_experiment ν z f F Δ x o ha hr

/-- No compact support is needed for the discrete identity. -/
theorem raw_covariance (ν : CriticalState) (z : ℝ → NormalizationFactor) (H : Point 2 → Tensor)
    (f : Fin m → RealTest) (s : ℕ) (M Δ : ℝ) (o : Site) (ha : 0 < a) (hr : 0 < r) :
    raw ν z H f s M a =
      factor z Δ r a ^ m * raw ν z (fun y => H (r • y + latticePoint a o))
        (fun i => transport Δ (latticePoint a o) r (f i)) s M (a/r) := by
  rw [raw, raw, ← (Equiv.addRight o).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  simp only [Equiv.coe_addRight, move_point a hr]
  exact shift_experiment ν z f _ Δ x o ha hr

theorem raw_dilate (ν : CriticalState) (z : ℝ → NormalizationFactor) (H : Point 2 → Tensor)
    (_hf : IsCompactFamily f) (s : ℕ) (M Δ : ℝ) (o : Site) (ha : 0 < a) (hr : 0 < r) :
    raw ν z H f s M a =
      factor z Δ r a ^ m * raw ν z (fun y => H (r • y + latticePoint a o))
        (fun i => transport Δ (latticePoint a o) r (f i)) s M (a/r) :=
  raw_covariance ν z H f s M Δ o ha hr

theorem coarse_side (h : ℝ) (ha : 0 < a) (hr : 0 < r) :
    coarseSide (h/r) (a/r)⁻¹ = coarseSide h a⁻¹ := by
  unfold coarseSide
  congr 1
  field_simp

theorem coarse_cutoff (b ω : ℝ) (hh : 0 < h) (hr : 0 < r) :
    b * r ^ (-ω) * coarseCutoff ω (h/r) = b * coarseCutoff ω h := by
  rw [coarseCutoff, coarseCutoff, Real.div_rpow hh.le hr.le, mul_assoc,
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos hr _).ne']

theorem sweep_dilate (ν : CriticalState) (z : ℝ → NormalizationFactor) (H : Point 2 → Tensor)
    (hf : IsCompactFamily f) (b ω Δ : ℝ) (o : Site)
    (hh : 0 < h) (ha : 0 < a) (hr : 0 < r) :
    sweep ν z H f b ω (h,a) =
      factor z Δ r a ^ m * sweep ν z (fun y => H (r • y + latticePoint a o))
        (fun i => transport Δ (latticePoint a o) r (f i)) (b*r^(-ω)) ω (h/r,a/r) := by
  simp only [sweep, coarse_side h ha hr, coarse_cutoff b ω hh hr]
  exact raw_dilate ν z H hf _ _ Δ o ha hr

end StressTensor.Experiment.Scale
end
