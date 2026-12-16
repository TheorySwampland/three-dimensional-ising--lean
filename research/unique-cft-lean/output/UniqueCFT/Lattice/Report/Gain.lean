module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! Calibration on a bounded interval of logarithmic gains. Uniform
finite-record derivative bounds pass to the pointwise limit as slope
bounds, without differentiating an infinite conditional probability. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter Set
open scoped Topology

/-- The output probability increases at a rate between c and C. -/
structure GainBand (P : ℝ → ℝ) (h c C : ℝ) : Prop where
  positive : 0 < c
  upper : 0 < C
  slope : ∀ x ∈ Icc (-h) h, ∀ y ∈ Icc (-h) h, x ≤ y →
    c * (y - x) ≤ P y - P x ∧ P y - P x ≤ C * (y - x)

namespace GainBand

variable {P Q : ℝ → ℝ} {h c C : ℝ}

theorem of_derivative (hc : 0 < c) (hC : 0 < C)
    (hD : ∀ t ∈ Icc (-h) h, ∃ d ∈ Icc c C, HasDerivAt P d t) : GainBand P h c C := by
  refine ⟨hc, hC, ?_⟩
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  have hdiff (t) (ht : t ∈ Icc x y) : DifferentiableAt ℝ P t := by
    obtain ⟨d, _, hd⟩ := hD t (Icc_subset_Icc hx.1 hy.2 ht)
    exact hd.differentiableAt
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope P hlt
    (fun t h => (hdiff t h).continuousAt.continuousWithinAt)
    (fun t h => (hdiff t (Ioo_subset_Icc_self h)).differentiableWithinAt)
  obtain ⟨d, hd, hder⟩ := hD t (Icc_subset_Icc hx.1 hy.2 (Ioo_subset_Icc_self ht))
  rw [← hder.deriv, he] at hd
  exact ⟨(le_div_iff₀ (sub_pos.mpr hlt)).mp hd.1, (div_le_iff₀ (sub_pos.mpr hlt)).mp hd.2⟩

/-- It is enough for each fixed gain to have a limiting probability. -/
theorem of_finite {F : ℕ → ℝ → ℝ} (hc : 0 < c) (hC : 0 < C)
    (hD : ∀ᶠ n in atTop, ∀ t ∈ Icc (-h) h, ∃ d ∈ Icc c C, HasDerivAt (F n) d t)
    (hlim : ∀ t ∈ Icc (-h) h, Tendsto (fun n => F n t) atTop (𝓝 (P t))) :
    GainBand P h c C := by
  refine ⟨hc, hC, ?_⟩
  intro x hx y hy hxy
  have ht := (hlim y hy).sub (hlim x hx)
  have hbounds := hD.mono fun n hn => (of_derivative hc hC hn).slope x hx y hy hxy
  exact ⟨ge_of_tendsto ht (hbounds.mono fun _ hu => hu.1),
    le_of_tendsto ht (hbounds.mono fun _ hu => hu.2)⟩

theorem abs_bounds (hb : GainBand P h c C) {x y : ℝ}
    (hx : x ∈ Icc (-h) h) (hy : y ∈ Icc (-h) h) :
    c * |y - x| ≤ |P y - P x| ∧ |P y - P x| ≤ C * |y - x| := by
  have hf (x y : ℝ) (hx : x ∈ Icc (-h) h) (hy : y ∈ Icc (-h) h) (hle : x ≤ y) :
      c * |y - x| ≤ |P y - P x| ∧ |P y - P x| ≤ C * |y - x| := by
    have hd := hb.slope x hx y hy hle
    rw [abs_of_nonneg (sub_nonneg.mpr hle),
      abs_of_nonneg ((mul_nonneg hb.positive.le (sub_nonneg.mpr hle)).trans hd.1)]
    exact hd
  rcases le_total x y with hxy | hyx
  · exact hf x y hx hy hxy
  · rw [abs_sub_comm, abs_sub_comm (P y)]
    exact hf y x hy hx hyx

theorem continuousOn (hb : GainBand P h c C) : ContinuousOn P (Icc (-h) h) := by
  intro x hx
  refine Metric.continuousWithinAt_iff.mpr fun ε hε => ⟨ε / C, div_pos hε hb.upper, ?_⟩
  intro y hy hxy
  rw [Real.dist_eq] at hxy ⊢
  exact (hb.abs_bounds hx hy).2.trans_lt ((lt_div_iff₀' hb.upper).mp hxy)

/-- Solvability and the sharp bound on the displacement from zero. -/
theorem calibrate (hb : GainBand P h c C) (hh : 0 < h) {target : ℝ}
    (hnear : |P 0 - target| < c * h) :
    ∃ t ∈ Icc (-h) h, P t = target ∧ |t| ≤ |P 0 - target| / c ∧
      ∀ u ∈ Icc (-h) h, P u = target → u = t := by
  have hx : 0 ∈ Icc (-h) h := ⟨neg_nonpos.mpr hh.le, hh.le⟩
  have hle : -h ≤ h := hx.1.trans hx.2
  have hl := (hb.slope _ (left_mem_Icc.mpr hle) 0 hx hx.1).1
  have hr := (hb.slope 0 hx _ (right_mem_Icc.mpr hle) hx.2).1
  have htarg : target ∈ Icc (P (-h)) (P h) :=
    ⟨by linarith only [hl, (abs_lt.mp hnear).2], by linarith only [hr, (abs_lt.mp hnear).1]⟩
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hle hb.continuousOn htarg
  refine ⟨t, ht, he, ?_, ?_⟩
  · rw [le_div_iff₀' hb.positive]
    simpa only [he, sub_zero, abs_sub_comm target] using (hb.abs_bounds hx ht).1
  · intro u hu heu
    have hd := (hb.abs_bounds ht hu).1
    rw [he, heu, sub_self, abs_zero] at hd
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right hd hb.positive))

/-- Stability needs a comparison at one gain only. -/
theorem root_gap (hb : GainBand P h c C) {t u δ : ℝ}
    (ht : t ∈ Icc (-h) h) (hu : u ∈ Icc (-h) h) (he : P t = Q u)
    (hδ : |P u - Q u| ≤ δ) : |u - t| ≤ δ / c := by
  rw [le_div_iff₀' hb.positive]
  exact (hb.abs_bounds ht hu).1.trans (he.symm ▸ hδ)

/-- The additional displacement of the output rule due to calibration.
This is a one-step bound and does not sum the initial approximation
error over all prior levels. -/
theorem calibrated_distance {Z : Type*} [PseudoMetricSpace Z]
    (hb : GainBand P h c C) {t u δ D L : ℝ}
    (ht : t ∈ Icc (-h) h) (hu : u ∈ Icc (-h) h) (he : P t = Q u)
    (hδ : |P u - Q u| ≤ δ) (hL : 0 ≤ L) {F G : ℝ → Z}
    (hlip : dist (F t) (F u) ≤ L * |u - t|) (hd : dist (F u) (G u) ≤ D) :
    dist (F t) (G u) ≤ L * (δ / c) + D :=
  (dist_triangle _ (F u) _).trans
    (add_le_add (hlip.trans (mul_le_mul_of_nonneg_left (hb.root_gap ht hu he hδ) hL)) hd)

end GainBand
end UniqueCFT.Report
end
