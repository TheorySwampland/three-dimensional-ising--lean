module

public import StressTensor.Unit.Fixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A dual description of a power-small error on the actual exterior
record. This permits changes of cubic axes and finite linear combinations
without any assumption that the finite records are nested. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit

open Filter MeasureTheory QFTModel.Ising3D
open UniqueCFT.Mixing
open UniqueCFT.Report.Spatial (Cube)
open StressTensor.Mirror
open scoped Topology RealInnerProductSpace

/-- Uniform in the nominal cell scale S, for each fixed fraction ρ.
The test H ranges over the entire exterior spin record. -/
structure Bound (ν : CriticalState) (F : ℝ → SpinConfiguration → ℝ) (τ : ℝ) : Prop where
  cylinder : ∀ S, ∃ D, SpinLocal D (F S)
  cost : ∀ ρ : ℝ, 0 < ρ → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop,
    ∀ S : ℝ, R ≤ S → S ≤ 2 * R → ∀ H : SpinConfiguration → ℝ,
    SpinLocal (rim (ρ * R)) H →
      |∫ σ, F S σ * H σ ∂ν.val.toMeasure| ≤ C * R ^ (-3 - τ) * rms ν H

variable {ν : CriticalState} {F G : ℝ → SpinConfiguration → ℝ} {τ δ : ℝ}

theorem Bound.weaken (h : Bound ν F τ) (hd : δ ≤ τ) : Bound ν F δ := by
  refine ⟨h.cylinder, fun ρ hp => ?_⟩
  obtain ⟨C, hc, he⟩ := h.cost ρ hp
  refine ⟨C, hc, ?_⟩
  filter_upwards [he, eventually_ge_atTop 1] with R hR hr S hs hu H hh
  exact (hR S hs hu H hh).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr (sub_le_sub_left hd _)) hc)
    (Real.sqrt_nonneg _))

theorem Bound.add (h : Bound ν F τ) (g : Bound ν G τ) :
    Bound ν (fun S σ => F S σ + G S σ) τ := by
  constructor
  · intro S
    obtain ⟨U, hu⟩ := h.cylinder S
    obtain ⟨V, hv⟩ := g.cylinder S
    exact ⟨U ∪ V, fun σ σ' e => congrArg₂ (· + ·)
      (hu.mono Finset.subset_union_left σ σ' e) (hv.mono Finset.subset_union_right σ σ' e)⟩
  intro ρ hp
  obtain ⟨C, hc, he⟩ := h.cost ρ hp
  obtain ⟨D, hd, hf⟩ := g.cost ρ hp
  refine ⟨C + D, add_nonneg hc hd, ?_⟩
  filter_upwards [he, hf] with R hR hr S hs hu H hh
  obtain ⟨_, hv⟩ := h.cylinder S
  obtain ⟨_, hw⟩ := g.cylinder S
  simp only [add_mul]
  rw [integral_add ((hv.product hh).integrable ν.val) ((hw.product hh).integrable ν.val)]
  exact (abs_add_le _ _).trans (add_le_add (hR S hs hu H hh) (hr S hs hu H hh))

theorem Bound.smul (h : Bound ν F τ) (a : ℝ) :
    Bound ν (fun S σ => a * F S σ) τ := by
  constructor
  · intro S
    obtain ⟨U, hu⟩ := h.cylinder S
    exact ⟨U, fun σ σ' e => congrArg (a * ·) (hu σ σ' e)⟩
  intro ρ hp
  obtain ⟨C, hc, he⟩ := h.cost ρ hp
  refine ⟨|a| * C, by positivity, ?_⟩
  filter_upwards [he] with R hR S hs hu H hh
  simp only [mul_assoc a, integral_const_mul, abs_mul]
  exact (mul_le_mul_of_nonneg_left (hR S hs hu H hh) (abs_nonneg a)).trans_eq (by ring)

theorem Bound.relabel (h : Bound ν F τ) (a : Cube) :
    Bound ν (fun S σ => F S (σ ∘ a.site)) τ := by
  constructor
  · intro S
    obtain ⟨U, hu⟩ := h.cylinder S
    refine ⟨U.image a.site, fun σ σ' e => hu _ _ fun i hi => ?_⟩
    exact e _ (Finset.mem_image_of_mem _ hi)
  intro ρ hp
  obtain ⟨C, hc, he⟩ := h.cost ρ hp
  refine ⟨C, hc, ?_⟩
  filter_upwards [he] with R hR S hs hu H hh
  obtain ⟨_, hf⟩ := h.cylinder S
  let J (σ : SpinConfiguration) := H (σ ∘ a.site.symm)
  have hj : SpinLocal (rim (ρ * R)) J := by
    intro σ σ' e
    refine hh _ _ fun i hi => e _ ?_
    exact mem_rim.mpr ((Contact.cube_radius a⁻¹ i).trans (mem_rim.mp hi))
  have eq (σ : SpinConfiguration) : J (σ ∘ a.site) = H σ := by
    apply congrArg H
    funext i
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  have hm := a.spin ν (hf.product hj)
  have hn := a.spin ν hj.square
  change (∫ σ, F S (σ ∘ a.site) * J (σ ∘ a.site) ∂ν.val.toMeasure) = _ at hm
  change (∫ σ, J (σ ∘ a.site) ^ 2 ∂ν.val.toMeasure) = _ at hn
  simp only [eq] at hm hn
  rw [hm, rms, hn]
  exact hR S hs hu J hj

section Duality

variable {D U : Finset Site} {f g : SpinConfiguration → ℝ} {t : ℝ}

/-- A forecast paired with any shell test is the unprojected pairing. -/
theorem forecast_pair (ν : CriticalState) (hf : SpinLocal D f) (hg : SpinLocal (rim t) g) :
    ⟪forecast ν hf t, reading ν hg⟫ = ∫ σ, f σ * g σ ∂ν.val.toMeasure := by
  rw [L2.inner_def, ← recordPrediction_pair ν.val hf hg]
  refine integral_congr_ae ?_
  filter_upwards [Q_ae ν t hf, reading_ae ν hg] with σ hs hz
  rw [forecast, hs, hz, Real.inner_apply]

theorem forecast_le (hf : SpinLocal D f) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ H, SpinLocal (rim t) H →
      |∫ σ, f σ * H σ ∂ν.val.toMeasure| ≤ C * rms ν H) :
    ‖forecast ν hf t‖ ≤ C := by
  have hp := recordPrediction_local ν.val D (rim t) f
  have he : forecast ν hf t = reading ν hp :=
    Lp.ext ((Q_ae ν t hf).trans (reading_ae ν hp).symm)
  have hu := h _ hp
  rw [← forecast_pair ν hf hp, rms_reading ν hp, ← he, real_inner_self_eq_norm_sq,
    abs_of_nonneg (sq_nonneg _), sq] at hu
  rcases (norm_nonneg (forecast ν hf t)).eq_or_lt with hz | hpos
  · rwa [← hz]
  exact le_of_mul_le_mul_right hu hpos

theorem difference_support (hf : SpinLocal D f) (hg : SpinLocal U g) (a : ℝ) :
    SpinLocal (D ∪ U) (fun σ => f σ - a * g σ) :=
  fun σ σ' e => congrArg₂ (· - ·) (hf.mono Finset.subset_union_left σ σ' e)
    (congrArg (a * ·) (hg.mono Finset.subset_union_right σ σ' e))

theorem difference_forecast (ν : CriticalState) (hf : SpinLocal D f) (hg : SpinLocal U g)
    (a t : ℝ) : forecast ν (difference_support hf hg a) t =
      forecast ν hf t - a • forecast ν hg t := by
  have he : reading ν (difference_support hf hg a) = reading ν hf - a • reading ν hg := by
    apply Lp.ext
    filter_upwards [reading_ae ν (difference_support hf hg a), reading_ae ν hf, reading_ae ν hg,
      Lp.coeFn_sub (reading ν hf) (a • reading ν hg), Lp.coeFn_smul a (reading ν hg)]
      with σ hs hu hv hd hm
    rw [hs, hd, Pi.sub_apply, hm, Pi.smul_apply, smul_eq_mul, hu, hv]
  rw [forecast, he, map_sub, map_smul]
  rfl

/-- Passing between actual L² estimates and all finite-record pairings
does not change the exponent or the constants. -/
theorem bound_iff {V : ℝ → Finset Site} (hf : ∀ S, SpinLocal (V S) (F S))
    (hg : SpinLocal U g) (d : ℝ → ℝ) :
    Bound ν (fun S σ => F S σ - d S * g σ) τ ↔
    ExteriorEstimate (fun S => forecast ν (hf S)) (forecast ν hg) d τ := by
  constructor
  · intro h ρ hρ
    obtain ⟨C, hc, he⟩ := h.cost ρ hρ
    refine ⟨C, hc, ?_⟩
    filter_upwards [he, eventually_gt_atTop 0] with R hR hr S hs hu
    rw [← difference_forecast ν (hf S) hg]
    exact forecast_le _ (by positivity) (hR S hs hu)
  intro h
  refine ⟨fun S => ⟨_, difference_support (hf S) hg (d S)⟩, fun ρ hρ => ?_⟩
  obtain ⟨C, hc, he⟩ := h ρ hρ
  refine ⟨C, hc, ?_⟩
  filter_upwards [he] with R hR S hs hu H hh
  rw [← forecast_pair ν (difference_support (hf S) hg (d S)) hh,
    difference_forecast ν (hf S) hg, rms_reading ν hh]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hR S hs hu) (norm_nonneg _))

end Duality
end StressTensor.Unit
end
