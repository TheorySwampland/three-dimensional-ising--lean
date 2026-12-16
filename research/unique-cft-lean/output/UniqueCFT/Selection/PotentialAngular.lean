module

public import UniqueCFT.Selection.PotentialRadiusLimit
import Mathlib.Tactic.Linarith

/-! The physical angle lies in the fixed proportional interval
[η/4, η/3]. At each fixed η, sufficiently late fine apertures lie below
every physical angle. No rate is imposed between the two indices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set
open scoped Topology

/-- Angular table of the raw reading at a pair of absolute log-radii. -/
def angularTable (ρ : ℝ → ℝ) (U : ℝ × ℝ → ℝ → ℝ) (ε : ℕ → ℝ) (i : ℕ) (z : ℝ × ℝ) : ℝ :=
  angleAverage ρ (U z) (ε i)

/-- A fixed proportional angle window. The underlying probability law
can be chosen independently of the table density. -/
def physicalAngle {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (β : Ω → ℝ)
    (U : ℝ × ℝ → ℝ → ℝ) (η : ℝ) (z : ℝ × ℝ) : ℝ :=
  ∫ w, U z (η * β w) ∂μ

variable {ρ : ℝ → ℝ} {U : ℝ × ℝ → ℝ → ℝ} {ε : ℕ → ℝ} {p η α a b B : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {β : Ω → ℝ} {k : ℕ → ℕ}

/-- Integrating the raw reading over the angular law preserves measurability. -/
theorem angularTable.measurable (hρ : Measurable ρ) (hU : Measurable (Function.uncurry U))
    (ε : ℕ → ℝ) (i : ℕ) : Measurable (angularTable ρ U ε i) := by
  have hm : Measurable (Function.uncurry (fun z u => ρ u * U z (ε i * u))) :=
    (hρ.comp measurable_snd).mul (hU.comp (measurable_fst.prodMk
      (measurable_const.mul measurable_snd)))
  unfold angularTable angleAverage
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact hm.stronglyMeasurable.integral_prod_right.measurable

theorem physicalAngle.measurable (hU : Measurable (Function.uncurry U)) (hb : Measurable β)
    (η : ℝ) : Measurable (physicalAngle μ β U η) := by
  have hm : Measurable (Function.uncurry (fun z w => U z (η * β w))) :=
    hU.comp (measurable_fst.prodMk (measurable_const.mul (hb.comp measurable_snd)))
  exact hm.stronglyMeasurable.integral_prod_right.measurable

/-- Monotone readings are bounded on the interior angle window. -/
theorem physicalAngle.integrable (hU : Measurable (Function.uncurry U)) (hη : 0 < η)
    (hb : Measurable β) (hw : ∀ᵐ w ∂μ, β w ∈ Icc (1 / 4 : ℝ) (1 / 3))
    {z : ℝ × ℝ} (hm : MonotoneOn (U z) (Ioc 0 η)) :
    Integrable (fun w => U z (η * β w)) μ := by
  have hm' : Measurable (fun w => U z (η * β w)) :=
    hU.comp (measurable_const.prodMk (measurable_const.mul hb))
  apply (integrable_const (|U z (η / 4)| + |U z (η / 3)|)).mono' hm'.aestronglyMeasurable
  filter_upwards [hw] with w hβ
  have hl : η / 4 ≤ η * β w := by linarith only [mul_le_mul_of_nonneg_left hβ.1 hη.le]
  have hu : η * β w ≤ η / 3 := by linarith only [mul_le_mul_of_nonneg_left hβ.2 hη.le]
  have hx : η * β w ∈ Ioc 0 η := ⟨by linarith, by linarith⟩
  have h₁ := hm (show η / 4 ∈ Ioc 0 η from ⟨by linarith, by linarith⟩) hx hl
  have h₂ := hm hx (show η / 3 ∈ Ioc 0 η from ⟨by linarith, by linarith⟩) hu
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith only [h₁, neg_le_abs (U z (η / 4)), abs_nonneg (U z (η / 3))],
    by linarith only [h₂, le_abs_self (U z (η / 3)), abs_nonneg (U z (η / 4))]⟩

/-- At every sufficiently small fixed aperture, the physical window is
controlled by the difference between the fixed and moving angular tables. -/
theorem AngleDensity.iterated_comparison (h : AngleDensity ρ p)
    (hU : Measurable (Function.uncurry U)) (hb : Measurable β)
    (hw : ∀ᵐ w ∂μ, β w ∈ Icc (1 / 4 : ℝ) (1 / 3))
    (hk : Tendsto k atTop atTop) (he : Tendsto ε atTop (𝓝[>] 0))
    (hm : ∀ᶠ i in atTop, ∀ᵐ z ∂radiusLaw a b, MonotoneOn (U (logRadii z)) (Ioc 0 (ε i)))
    (hi : ∀ᶠ i in atTop, ∀ᵐ z ∂radiusLaw a b,
      IntervalIntegrable (fun u => ρ u * U (logRadii z) (ε i * u)) volume 0 1) :
    ∀ᶠ ij in iteratedTail, ∀ᵐ z ∂radiusLaw a b,
      |physicalAngle μ β U (ε ij.1) (logRadii z) - angularTable ρ U ε (k ij.2) (logRadii z)| ≤
        angleCost p * (angularTable ρ U ε ij.1 (logRadii z) -
          angularTable ρ U ε (k ij.2) (logRadii z)) := by
  have hpos : ∀ᶠ i in atTop, 0 < ε i := he.eventually self_mem_nhdsWithin
  apply eventually_curry_iff.mpr
  filter_upwards [hpos, hm, hi] with i hη hmi hi'
  have hsmall := ((he.comp hk).mono_right nhdsWithin_le_nhds).eventually
    (gt_mem_nhds (show 0 < ε i / 4 by positivity))
  filter_upwards [hk.eventually hi, hk.eventually hpos, hsmall] with j hj hε hle
  filter_upwards [hmi, hi', hj] with z hmz hi₁ hi₂
  refine h.compare_window hmz hε ?_ hi₂ hi₁ (physicalAngle.integrable hU hη hb hw hmz)
  filter_upwards [hw] with w hβ
  change ε (k j) < ε i / 4 at hle
  exact ⟨by linarith only [hle, mul_le_mul_of_nonneg_left hβ.1 hη.le],
    by linarith only [mul_le_mul_of_nonneg_left hβ.2 hη.le]⟩

variable {φ : ℝ → ℝ} {χ : ℝ × ℝ → ℝ} {T L : ℕ → ℕ} {e t r D R : ℕ → ℝ}

/-- Passage to the physical angle and radius windows. The decline of
the one-sided derivative error r need not have a prescribed rate. -/
theorem ApertureControl.angular_test
    (h : ApertureControl (radiusTables α a b (angularTable ρ U ε)) T L D R)
    (hM : PotentialControl (radiusTables α a b (angularTable ρ U ε)) T L e)
    (hk : Tendsto k atTop atTop)
    (ht : QuietSequence (radiusTables α a b (angularTable ρ U ε)) T L k t)
    (hφ : TimeTest φ) (hχ : LabelTest χ a b B)
    (hα : 0 < α) (hr : Tendsto r atTop (𝓝 0))
    (hf : ∀ᶠ i in atTop, RadiusData α a b (angularTable ρ U ε i))
    (hg : QuietSlices α a b (angularTable ρ U ε) T r)
    (hρ : AngleDensity ρ p) (hU : Measurable (Function.uncurry U)) (hb : Measurable β)
    (hw : ∀ᵐ w ∂μ, β w ∈ Icc (1 / 4 : ℝ) (1 / 3)) (he : Tendsto ε atTop (𝓝[>] 0))
    (hm : ∀ᶠ i in atTop, ∀ᵐ z ∂radiusLaw a b, MonotoneOn (U (logRadii z)) (Ioc 0 (ε i)))
    (hi : ∀ᶠ i in atTop, ∀ᵐ z ∂radiusLaw a b,
      IntervalIntegrable (fun u => ρ u * U (logRadii z) (ε i * u)) volume 0 1) :
    Tendsto (fun ij => radiusTest a b φ χ (physicalAngle μ β U (ε ij.1)) (t ij.2) -
      endpointSample (radiusTables α a b (angularTable ρ U ε)) k t ij) iteratedTail (𝓝 0) := by
  refine h.radius_test (P := fun ij => physicalAngle μ β U (ε ij.1)) hM hk ht hφ hχ
    hα (angleCost_pos hρ.pos).le hr hf hg ?_
  filter_upwards [hρ.iterated_comparison hU hb hw hk he hm hi] with ij hij
  exact ⟨physicalAngle.measurable hU hb _, hij⟩

end UniqueCFT.Selection
end
