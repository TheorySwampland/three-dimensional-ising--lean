module

public import StressTensor.Mirror.ShellRatio
public import StressTensor.Route.Geometry.Axis
public import UniqueCFT.Lattice.Mirror.Translate
import IsingI.Harnack.Cut

/-! Pairing two translated readings against the actual critical measure.
Replace both simultaneously by predictions on their first exterior layers.
The layers may touch each other but not the opposite open interiors. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open Filter MeasureTheory QFTModel.Ising3D
open StressTensor.Mirror
open UniqueCFT.Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open IsingI.Harnack (radius_triangle radius_symm coord_bound)
open scoped RealInnerProductSpace

variable {S T : Finset Site} {F H : SpinConfiguration → ℝ}
  {t s : ℝ} {d : Site} {N : ℕ}

theorem predicted (ν : CriticalState) (hF : SpinLocal S F) (hH : SpinLocal T H)
    (hs : Inside t S) (ht : ∀ i ∈ T, ⌊t⌋₊ < latticeRadius i) :
    (∫ σ, recordPrediction ν.val S (rim t) F σ * H σ ∂ν.val.toMeasure) =
      ∫ σ, F σ * H σ ∂ν.val.toMeasure := by
  refine Eq.trans ?_ (Q_pair ν hF hH hs ht)
  apply integral_congr_ae
  filter_upwards [Q_ae ν t hF] with σ he
  rw [he]

theorem shifted_rim (h : (⌊t⌋₊ + 1) + (⌊s⌋₊ + 1) ≤ latticeRadius d) :
    ∀ x ∈ translate (-d) (rim t), ⌊s⌋₊ < latticeRadius x := by
  intro x hx
  rw [mem_translate, sub_neg_eq_add, mem_rim] at hx
  have hd := radius_triangle d (x+d) 0
  rw [radius_symm d (x+d), add_sub_cancel_right, sub_zero, sub_zero, hx] at hd
  omega

theorem translate_pair (ν : CriticalState) (hF : SpinLocal S F) (hH : SpinLocal T H)
    (d : Site) :
    (∫ σ, F σ * shiftReading d H σ ∂ν.val.toMeasure) =
      ∫ σ, H σ * shiftReading (-d) F σ ∂ν.val.toMeasure := by
  rw [← (hF.product (hH.shift d)).integral_translate ν (-d)]
  apply integral_congr_ae
  exact Eventually.of_forall fun σ => by simp [shiftReading, add_assoc, mul_comm]

theorem reading_shift_norm (ν : CriticalState) (hF : SpinLocal S F) (d : Site) :
    ‖reading ν (hF.shift d)‖ = ‖reading ν hF‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [reading_norm_sq, reading_norm_sq]
  exact hF.square.integral_translate ν d

theorem forecast_eq_reading (ν : CriticalState) (hF : SpinLocal S F) (t : ℝ) :
    forecast ν hF t = reading ν (recordPrediction_local ν.val S (rim t) F) :=
  Lp.ext ((Q_ae ν t hF).trans (reading_ae ν (recordPrediction_local ν.val S (rim t) F)).symm)

theorem reading_pair_bound (ν : CriticalState) (hF : SpinLocal S F) (hH : SpinLocal T H) :
    |∫ σ, F σ * H σ ∂ν.val.toMeasure| ≤ ‖reading ν hF‖ * ‖reading ν hH‖ := by
  have he : ⟪reading ν hF, reading ν hH⟫ = ∫ σ, F σ * H σ ∂ν.val.toMeasure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [reading_ae ν hF, reading_ae ν hH] with σ hf hh
    rw [hf, hh, Real.inner_apply]
  rw [← he]
  exact abs_real_inner_le_norm _ _

theorem forecast_pair (ν : CriticalState) (hf : SpinLocal S F) (hh : SpinLocal T H)
    (hs : Inside t S) (ht : Inside s T)
    (hd : (⌊t⌋₊ + 1) + (⌊s⌋₊ + 1) ≤ latticeRadius d) :
    |∫ σ, F σ * shiftReading d H σ ∂ν.val.toMeasure| ≤
      ‖forecast ν hf t‖ * ‖forecast ν hh s‖ := by
  have hp (x : Site) (hx : x ∈ translate d T) : ⌊t⌋₊ < latticeRadius x := by
    have h₁ := ht _ (mem_translate.mp hx)
    have h₂ := radius_triangle d x 0
    rw [radius_symm d x, sub_zero, sub_zero] at h₂
    omega
  have hg := recordPrediction_local ν.val S (rim t) F
  have hk := recordPrediction_local ν.val T (rim s) H
  rw [← predicted ν hf (hh.shift d) hs hp, translate_pair ν hg hh d,
    ← predicted ν hh (hg.shift (-d)) ht (shifted_rim hd),
    forecast_eq_reading, forecast_eq_reading, mul_comm]
  have h := reading_pair_bound ν hk (hg.shift (-d))
  rw [reading_shift_norm] at h
  exact h

theorem forecast_square (ν : CriticalState) (hf : SpinLocal S F)
    (hs : Inside t S) (hn : 2 * (⌊t⌋₊ + 1) ≤ N) :
    |∫ σ, F σ * shiftReading (axis (N : ℤ)) F σ ∂ν.val.toMeasure| ≤
      ‖forecast ν hf t‖ ^ 2 := by
  rw [sq]
  apply forecast_pair ν hf hf hs hs
  have h : N ≤ latticeRadius (axis (N : ℤ)) := by
    simpa [axis] using coord_bound (axis (N : ℤ)) 2
  omega

end StressTensor.Route
end
