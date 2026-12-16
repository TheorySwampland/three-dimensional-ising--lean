module

public import UniqueCFT.Selection.PotentialLaw
public import UniqueCFT.Selection.PotentialBump
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith

/-! Smooth time and radius tests localized near prescribed labels. The
reference label measure is normalized on the whole interval, hence the
factor of its length in each of the one-dimensional densities. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set
open scoped ContDiff Interval Topology ENNReal

variable {a b c d δ B : ℝ} {φ : ℝ → ℝ} {χ : ℝ × ℝ → ℝ}

/-- Product of two localized smooth log-radius densities. -/
def labelBump (a b c d : ℝ) (φ : ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  ((b - a) * φ (x.1 - c)) * ((b - a) * φ (x.2 - d))

theorem labelBump.smooth (h : ContDiff ℝ ∞ φ) (a b c d : ℝ) : ContDiff ℝ ∞ (labelBump a b c d φ) := by
  unfold labelBump
  fun_prop

/-- Localization of one label with a prescribed margin to the endpoints. -/
theorem TimeTest.label_integral (h : TimeTest φ) (ha : a + δ ≤ c) (hb : c + δ ≤ b)
    (hδ : 0 < δ) (hs : tsupport φ ⊆ Ioo (-δ) δ) :
    (∫ x, (b - a) * φ (x - c) ∂uniformLabel a b) = 1 := by
  have hab : a < b := by linarith only [ha, hb, hδ]
  rw [integral_const_mul, uniformLabel.integral hab, intervalIntegral.integral_of_le hab.le,
    setIntegral_eq_integral_of_forall_compl_eq_zero, integral_sub_right_eq_self, h.integral]
  intro x hx
  by_contra hn
  have hmem := hs (subset_tsupport φ (Function.mem_support.mpr hn))
  exact hx ⟨by linarith only [ha, hmem.1], by linarith only [hb, hmem.2]⟩

/-- Every interior pair of labels has normalized smooth tests with
arbitrarily small compact support in both labels and time. -/
theorem PhysicalDensity.exists_local (hδ : 0 < δ)
    (hc : c ∈ Icc (a + δ) (b - δ)) (hd : d ∈ Icc (a + δ) (b - δ)) :
    ∃ (φ : ℝ → ℝ) (B : ℝ), PhysicalDensity φ (labelBump a b c d φ) a b B ∧
      ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ Ioo (-δ) δ := by
  obtain ⟨φ, hφ, hsmooth, _, hn, hs⟩ := TimeTest.exists_small hδ
  have hab : a < b := by linarith only [hc.1, hc.2, hδ]
  have := uniformLabel.probability hab
  have hχ := (labelBump.smooth hsmooth a b c d).continuous
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc a b ×ˢ Icc a b)).exists_bound_of_continuousOn hχ.continuousOn
  have hnn : 0 ≤ B := (norm_nonneg _).trans (hB (a, a) ⟨⟨le_rfl, hab.le⟩, le_rfl, hab.le⟩)
  refine ⟨φ, B, ⟨hφ, ⟨hab, hnn, hχ.measurable, ?_, ?_⟩, hn, ?_⟩, hsmooth, hs⟩
  · unfold labelSquare labelBump
    rw [integral_prod_mul (fun x => (b - a) * φ (x - c)) (fun y => (b - a) * φ (y - d)),
      hφ.label_integral hc.1 (by linarith only [hc.2]) hδ hs,
      hφ.label_integral hd.1 (by linarith only [hd.2]) hδ hs, mul_one]
  · filter_upwards [labelSquare.interior a b] with z hz
    exact (Real.norm_eq_abs _).symm.le.trans
      (hB z ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩)
  · exact Eventually.of_forall fun _ =>
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hab.le) (hn _))
        (mul_nonneg (sub_nonneg.mpr hab.le) (hn _))

/-- A sampled point has positive weight in both labels and time. -/
theorem PhysicalDensity.support (h : PhysicalDensity φ χ a b B) (t : ℝ) :
    ∀ᵐ z ∂testedRadii a b φ χ t, χ z.1 ≠ 0 ∧ φ (z.2 - t) ≠ 0 := by
  have hm : Measurable (fun z => ENNReal.ofReal (radiusWeight φ χ t z)) := by
    have h₁ := h.label.measurable
    have h₂ := h.time.smooth.continuous.measurable
    unfold radiusWeight
    fun_prop
  apply (ae_withDensity_iff hm).mpr
  refine Eventually.of_forall fun z hz => ?_
  have hp := (ENNReal.ofReal_pos.mp (pos_of_ne_zero hz)).ne'
  exact ⟨left_ne_zero_of_mul hp, right_ne_zero_of_mul hp⟩

/-- The three relative coordinates lie in the prescribed open neighborhood
under the joint physical law, for every auxiliary sampling measure. -/
theorem PhysicalDensity.local_sample {Ω : Type*} [MeasurableSpace Ω]
    (h : PhysicalDensity φ (labelBump a b c d φ) a b B) (hs : tsupport φ ⊆ Ioo (-δ) δ)
    (t : ℝ) (μ : Measure Ω) :
    ∀ᵐ z ∂physicalLaw a b φ (labelBump a b c d φ) t μ,
      |z.1.1.1 - c| < δ ∧ |z.1.1.2 - d| < δ ∧ |z.1.2 - t| < δ := by
  unfold physicalLaw
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (h.support t)] with z hz
  have hmem (x : ℝ) (hx : φ x ≠ 0) : |x| < δ :=
    abs_lt.mpr (hs (subset_tsupport φ (Function.mem_support.mpr hx)))
  exact ⟨hmem _ (right_ne_zero_of_mul (left_ne_zero_of_mul hz.1)),
    hmem _ (right_ne_zero_of_mul (right_ne_zero_of_mul hz.1)), hmem _ hz.2⟩

end UniqueCFT.Selection
end
