module

public import StressTensor.Contact.Coarse
public import StressTensor.Contact.Regime
public import StressTensor.Affine.Size
public import StressTensor.Unit.Ratio.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniformity in the two-scale order of limits. The width and the
support vary separately. The moment hypothesis is on the original
unscaled increment, before the factor s⁻³. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open Filter MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Unit (Channel)
open StressTensor.Mirror (forecast)
open scoped Topology

variable {ν : CriticalState} {ℓ : ℝ × ℝ} {o : Origin ν}
    {ω δ τ θ h R : ℝ} {N : ℕ} {j : Channel} {A : Tensor}

structure CoarseMargin (o : Origin ν) (ω δ τ θ : ℝ) (N : ℕ) : Prop extends Margin o ω δ θ where
  width : 0 < ω
  width_lt : ω < 1
  mirror : 0 < δ
  separation : 0 < δ - ω*(3+δ)
  rate : 0 < τ
  tail : 3 < N

abbrev CoarseEstimate (ν : CriticalState) (ℓ : ℝ × ℝ) (ω δ τ : ℝ) (N : ℕ) (j : Channel) :=
  Unit.Ratio.Estimate (fun h R => (coarseSide h R:ℝ)) (fun h R t =>
    ‖(coarse ν ω h j.polarization).exterior ν R t -
      (-1 / j.amount ℓ) • forecast ν j.support t‖) ω δ τ N

theorem coarse_cutoff_large (hw : 0 < ω) :
    Tendsto (coarseCutoff ω) (𝓝[>] 0) atTop := by
  refine ((tendsto_rpow_atTop hw).comp tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  change 0 < h at hh
  simp only [Function.comp_apply,coarseCutoff,Real.inv_rpow hh.le,Real.rpow_neg hh.le]

theorem coarse_radius_small (hw : ω < 1) :
    Tendsto (fun h => 4 * coarseCutoff ω h * h) (𝓝[>] 0) (𝓝 0) := by
  have hr := (Unit.Ratio.small_power (sub_pos.mpr hw)).const_mul 4
  rw [mul_zero] at hr
  refine hr.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  change 0 < h at hh
  rw [coarseCutoff,show 1 - ω = -ω + 1 by ring,Real.rpow_add_one hh.ne',mul_assoc]

theorem coarse_size_large (hh : 0 < h) :
    ∀ᶠ R in atTop, 2 ≤ h*R :=
  (tendsto_id.const_mul_atTop hh).eventually (eventually_ge_atTop 2)

theorem coarse_width_tendsto (hh : 0 < h) : Tendsto (coarseSide h) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [coarse_size_large hh,
    (tendsto_id.const_mul_atTop hh).eventually (eventually_ge_atTop (2*(n:ℝ)))] with R hR hn
  have he := (coarseSide_bounds hR).1
  change 2 * (n:ℝ) ≤ h*R at hn
  exact Nat.cast_le.mp (show (n:ℝ) ≤ (coarseSide h R:ℝ) by linarith only [he,hn])

theorem coarse_mass (hw : 0 < ω) (hm : Affine.MassBound ν A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ R in atTop,
      ‖Mirror.reading ν ((coarse ν ω h A).support R)‖ ≤ B * (coarseSide h R:ℝ)^(-3:ℝ) := by
  obtain ⟨B,hB,hb⟩ := hm
  refine ⟨B,hB,?_⟩
  filter_upwards [self_mem_nhdsWithin,(coarse_cutoff_large hw).eventually (eventually_ge_atTop 4)]
    with h hh hu
  filter_upwards [(coarse_width_tendsto hh).eventually hb] with R hr
  have hp : 0 < (coarseSide h R:ℝ) := by exact_mod_cast coarseSide_pos h R
  apply le_of_sq_le_sq _ (mul_nonneg hB (Real.rpow_nonneg hp.le _))
  rw [Mirror.reading_norm_sq]
  change (∫ σ, ((coarseSide h R:ℝ)^(-3:ℝ) *
    Affine.affineIncrement ν (coarseSide h R) (coarseCutoff ω h) A σ)^2 ∂ν.val.toMeasure) ≤ _
  simp only [mul_pow, integral_const_mul]
  rw [mul_comm (B^2)]
  exact mul_le_mul_of_nonneg_left (hr (coarseSide_odd _ _) _ hu) (sq_nonneg _)

theorem coarse_compensation (hθ : 0 < θ) (hω : ω * (3+θ) ≤ θ)
    (hh : 0 < h) (hh' : h ≤ 1) (hr : 0 < R) (hR : 2 ≤ h*R) :
    compensation θ R⁻¹ (8*((coarseSide h R:ℝ) * coarseCutoff ω h)) *
      (coarseSide h R:ℝ)^(-3:ℝ) ≤ 8^3 * 16^θ := by
  let s := (coarseSide h R:ℝ)
  let M := coarseCutoff ω h
  have hs : 0 < s := by unfold s; exact_mod_cast coarseSide_pos h R
  have hM : 0 < M := Real.rpow_pos_of_pos hh _
  have hu : R⁻¹ * (8 * (s * M)) ≤ 16 * (M * h) := by
    have he : s ≤ 2*(h*R) := (coarseSide_bounds hR).2
    calc
      _ ≤ R⁻¹ * (8 * ((2*(h*R)) * M)) := by gcongr
      _ = _ := by field_simp; norm_num
  change compensation θ R⁻¹ (8*(s*M)) * s ^ (-3:ℝ) ≤ _
  have hm : M^3 * (M*h)^θ ≤ 1 := by
    rw [Real.mul_rpow hM.le hh.le,← mul_assoc,← Real.rpow_ofNat M 3,← Real.rpow_add hM]
    unfold M coarseCutoff
    rw [← Real.rpow_mul hh.le,← Real.rpow_add hh]
    exact Real.rpow_le_one hh.le hh' (by linarith only [hω])
  rw [compensation,Real.rpow_neg hs.le,Real.rpow_ofNat]
  calc
    _ ≤ (8 * (s * M)) ^ 3 * (16 * (M*h))^θ * (s^3)⁻¹ := by gcongr
    _ = 8^3 * 16^θ * (M^3 * (M*h)^θ) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 16) (by positivity)]
      field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hm

end StressTensor.Contact
end
