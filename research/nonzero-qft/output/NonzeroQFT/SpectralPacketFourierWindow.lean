module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Spatial windows for Fourier positivity

A double integral over a square is an integral over the spatial difference, weighted
by the area of overlap of the square with its translate. After normalization by the
area of the square, this weight is bounded by one and tends to one.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace NonzeroQFT

/-- The square of radius `r` in the two spatial coordinates. -/
def spectralPacketWindow (r : ℝ) : Set (Fin 2 → ℝ) :=
  Icc (fun _ => -r) (fun _ => r)

private abbrev Spatial := Fin 2 → ℝ

private def windowOverlap (s : Set Spatial) (z : Spatial) : Set Spatial :=
  s ∩ (fun y => z + y) ⁻¹' s

private theorem integral_window_overlap {s : Set Spatial} (hs : MeasurableSet s)
    (hs' : (volume : Measure Spatial) s ≠ ∞) {f : Spatial → ℝ} (hf : Integrable f) :
    (∫ x in s, ∫ y in s, f (x - y)) =
      ∫ z, (volume : Measure Spatial).real (windowOverlap s z) * f z := by
  let μ : Measure Spatial := volume
  let ν : Measure Spatial := μ.restrict s
  have hν : IsFiniteMeasure ν := ⟨by simpa [ν] using hs'.lt_top⟩
  let shear : Spatial × Spatial ≃ᵐ Spatial × Spatial :=
    MeasurableEquiv.prodComm.trans
      ((MeasurableEquiv.shearSubRight Spatial).trans MeasurableEquiv.prodComm)
  have hshear : MeasurePreserving shear (μ.prod ν) (μ.prod ν) :=
    measurePreserving_sub_prod μ ν
  let g : Spatial × Spatial → ℝ :=
    ((fun p : Spatial × Spatial => p.1 + p.2) ⁻¹' s).indicator (fun p => f p.1)
  have hg : Integrable g (μ.prod ν) := by
    have hfst : Integrable (fun p : Spatial × Spatial => f p.1) (μ.prod ν) := by
      simpa only [mul_one] using hf.mul_prod (integrable_const (μ := ν) (1 : ℝ))
    exact hfst.indicator (hs.preimage (by fun_prop))
  have hgs : Integrable (g ∘ shear) (μ.prod ν) :=
    (hshear.integrable_comp hg.aestronglyMeasurable).2 hg
  calc
    (∫ x in s, ∫ y in s, f (x - y)) =
        ∫ x, ∫ y, (g ∘ shear) (x, y) ∂ν ∂μ := by
      rw [← integral_integral_indicator (fun x y => f (x - y)) hs]
      apply integral_congr_ae (ae_of_all _ fun x => ?_)
      apply integral_congr_ae (ae_of_all _ fun y => ?_)
      change s.indicator (fun x => f (x - y)) x =
        ((fun p : Spatial × Spatial => p.1 + p.2) ⁻¹' s).indicator
          (fun p => f p.1) (x - y, y)
      by_cases hx : x ∈ s <;> simp [hx]
    _ = ∫ p, (g ∘ shear) p ∂(μ.prod ν) := (integral_prod _ hgs).symm
    _ = ∫ p, g p ∂(μ.prod ν) := hshear.integral_comp' g
    _ = ∫ z, ∫ y, g (z, y) ∂ν ∂μ := integral_prod g hg
    _ = ∫ z, μ.real (windowOverlap s z) * f z ∂μ := by
      apply integral_congr_ae (ae_of_all _ fun z => ?_)
      have heq (y : Spatial) : g (z, y) =
          ((fun y => z + y) ⁻¹' s).indicator (fun _ => f z) y := by
        by_cases hy : z + y ∈ s <;> simp [g, hy]
      simp_rw [heq]
      rw [show ν = μ.restrict s from rfl, setIntegral_indicator (hs.preimage (by fun_prop)),
        setIntegral_const, smul_eq_mul]
      rfl

private theorem windowOverlap_eq (r : ℝ) (z : Spatial) :
    windowOverlap (spectralPacketWindow r) z =
      Icc (fun i => max (-r) (-r - z i)) (fun i => min r (r - z i)) := by
  ext y
  simp only [windowOverlap, spectralPacketWindow, mem_inter_iff, mem_preimage, mem_Icc,
    Pi.le_def, Pi.add_apply, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
    exact ⟨fun i => ⟨h₁ i, by linarith [h₃ i]⟩, fun i => ⟨h₂ i, by linarith [h₄ i]⟩⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨fun i => (h₁ i).1, fun i => (h₂ i).1⟩,
      ⟨fun i => by linarith [(h₁ i).2], fun i => by linarith [(h₂ i).2]⟩⟩

private theorem intervalOverlap_length (r t : ℝ) :
    min r (r - t) - max (-r) (-r - t) = 2 * r - |t| := by
  by_cases ht : 0 ≤ t
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonneg ht]
    ring
  · have ht' : t ≤ 0 := le_of_not_ge ht
    rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonpos ht']
    ring

private def windowWeight (r : ℝ) (z : Spatial) : ℝ :=
  max (1 - |z 0| / (2 * r)) 0 * max (1 - |z 1| / (2 * r)) 0

private theorem windowOverlap_area {r : ℝ} (hr : 0 < r) (z : Spatial) :
    (volume : Measure Spatial).real (windowOverlap (spectralPacketWindow r) z) =
      (2 * r) ^ 2 * windowWeight r z := by
  rw [windowOverlap_eq, measureReal_def, Real.volume_Icc_pi, ENNReal.toReal_prod]
  simp only [ENNReal.toReal_ofReal', intervalOverlap_length, Fin.prod_univ_two]
  have hw (t : ℝ) : max (2 * r - |t|) 0 = (2 * r) * max (1 - |t| / (2 * r)) 0 := by
    have hpos : 0 < 2 * r := by positivity
    rw [mul_max_of_nonneg _ _ hpos.le, mul_zero, mul_sub, mul_one, mul_div_cancel₀ _ hpos.ne']
  rw [hw, hw, windowWeight]
  ring

private theorem windowWeight_bounds {r : ℝ} (hr : 0 < r) (z : Spatial) :
    0 ≤ windowWeight r z ∧ windowWeight r z ≤ 1 := by
  have h (t : ℝ) : 0 ≤ max (1 - |t| / (2 * r)) 0 ∧ max (1 - |t| / (2 * r)) 0 ≤ 1 := by
    exact ⟨le_max_right .., max_le (sub_le_self _ (by positivity)) zero_le_one⟩
  exact ⟨mul_nonneg (h _).1 (h _).1,
    (mul_le_of_le_one_left (h _).1 (h _).2).trans (h _).2⟩

private theorem windowWeight_continuous (r : ℝ) : Continuous (windowWeight r) := by
  have h (i : Fin 2) : Continuous (fun z : Spatial => max (1 - |z i| / (2 * r)) 0) :=
    (continuous_const.sub ((continuous_apply i).abs.div_const _)).max continuous_const
  exact (h 0).mul (h 1)

private theorem windowWeight_tendsto (z : Spatial) :
    Tendsto (fun r : ℝ => windowWeight r z) atTop (𝓝 1) := by
  have hdiv (t : ℝ) : Tendsto (fun r : ℝ => |t| / (2 * r)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (|t| / 2)
    convert h using 1
    · ext r
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · simp
  have h (t : ℝ) : Tendsto (fun r : ℝ => max (1 - |t| / (2 * r)) 0) atTop (𝓝 1) := by
    simpa only [sub_zero, max_eq_left zero_le_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hdiv t)).max
        (tendsto_const_nhds (x := (0 : ℝ)))
  simpa only [windowWeight, mul_one] using (h (z 0)).mul (h (z 1))

/-- The normalized square-window integral converges to the integral of the difference kernel. -/
theorem tendsto_integral_window {f : (Fin 2 → ℝ) → ℝ} (hf : Integrable f) :
    Tendsto (fun r : ℝ => ((2 * r) ^ 2)⁻¹ *
      ∫ x in spectralPacketWindow r, ∫ y in spectralPacketWindow r, f (x - y))
      atTop (𝓝 (∫ x, f x)) := by
  have hlim : Tendsto (fun r : ℝ => ∫ z, windowWeight r z * f z) atTop (𝓝 (∫ z, f z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖f z‖) ?_ ?_ hf.norm ?_
    · exact Eventually.of_forall fun r =>
        ((windowWeight_continuous r).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      apply ae_of_all
      intro z
      rw [norm_mul, Real.norm_of_nonneg (windowWeight_bounds hr z).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (windowWeight_bounds hr z).2
    · apply ae_of_all
      intro z
      simpa only [one_mul] using (windowWeight_tendsto z).mul_const (f z)
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [integral_window_overlap (s := spectralPacketWindow r) measurableSet_Icc
    ((isCompact_Icc (α := Spatial)).measure_ne_top) hf]
  simp_rw [windowOverlap_area hr, mul_assoc, integral_const_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- An integrable translation kernel with nonnegative double integrals over all centered
squares has nonnegative spatial integral. -/
theorem integral_nonneg_of_window {f : (Fin 2 → ℝ) → ℝ} (hf : Integrable f)
    (h : ∀ r : ℝ, 0 < r →
      0 ≤ ∫ x in spectralPacketWindow r, ∫ y in spectralPacketWindow r, f (x - y)) :
    0 ≤ ∫ x, f x := by
  apply ge_of_tendsto (tendsto_integral_window hf)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact mul_nonneg (by positivity) (h r hr)

end NonzeroQFT
