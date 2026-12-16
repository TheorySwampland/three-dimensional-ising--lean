module

public import UniqueCFT.Selection.PotentialAngular
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Integral

/-! Actual probability laws for the integrated physical tests. The
additional sample space supplies the angle and may carry auxiliary
measurements. Only integrability of the joint reading is used when
identifying its expectation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set
open scoped Topology Interval ENNReal

/-- Nonnegative time and radius densities for the physical experiment. -/
structure PhysicalDensity (φ : ℝ → ℝ) (χ : ℝ × ℝ → ℝ) (a b B : ℝ) : Prop where
  time : TimeTest φ
  label : LabelTest χ a b B
  time_nonneg : ∀ u, 0 ≤ φ u
  label_nonneg : ∀ᵐ x ∂labelSquare a b, 0 ≤ χ x

/-- Weight of a label and time sample at the given center. -/
def radiusWeight (φ : ℝ → ℝ) (χ : ℝ × ℝ → ℝ) (t : ℝ) (z : (ℝ × ℝ) × ℝ) : ℝ :=
  χ z.1 * φ (z.2 - t)

/-- Test measure before adding the auxiliary angle law. -/
def testedRadii (a b : ℝ) (φ : ℝ → ℝ) (χ : ℝ × ℝ → ℝ) (t : ℝ) : Measure ((ℝ × ℝ) × ℝ) :=
  (radiusLaw a b).withDensity fun z => ENNReal.ofReal (radiusWeight φ χ t z)

variable {φ : ℝ → ℝ} {χ : ℝ × ℝ → ℝ} {a b B : ℝ}

theorem TimeTest.integrable (h : TimeTest φ) : Integrable φ := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    (by norm_num : (-1 : ℝ) ≤ 1)).mp (h.smooth.continuous.intervalIntegrable _ _ (μ := volume))
  apply hi.integrable_of_forall_notMem_eq_zero
  intro u hu
  exact (h.zero _ (le_of_not_gt fun hlt => hu (Ioo_subset_Ioc_self (abs_lt.mp hlt)))).1

theorem TimeTest.integral (h : TimeTest φ) : (∫ u, φ u) = 1 := by
  have hmass := h.mass
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    setIntegral_eq_integral_of_forall_compl_eq_zero] at hmass
  · exact hmass
  · intro u hu
    exact (h.zero _ (le_of_not_gt fun hlt => hu (Ioo_subset_Ioc_self (abs_lt.mp hlt)))).1

theorem PhysicalDensity.nonneg (h : PhysicalDensity φ χ a b B) (t : ℝ) :
    ∀ᵐ z ∂radiusLaw a b, 0 ≤ radiusWeight φ χ t z := by
  unfold radiusLaw observationLaw
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.label_nonneg] with z hz
  exact mul_nonneg hz (h.time_nonneg _)

theorem PhysicalDensity.weight (h : PhysicalDensity φ χ a b B) (t : ℝ) :
    Integrable (radiusWeight φ χ t) (radiusLaw a b) := by
  have hi : Integrable (fun u => φ (u - t)) :=
    (measurePreserving_add_right (volume : Measure ℝ) (-t)).integrable_comp_of_integrable
      h.time.integrable
  exact h.label.integrable.mul_prod hi

theorem PhysicalDensity.radii_probability (h : PhysicalDensity φ χ a b B) (t : ℝ) :
    IsProbabilityMeasure (testedRadii a b φ χ t) := by
  have := labelSquare.probability h.label.width
  constructor
  rw [testedRadii, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (h.weight t) (h.nonneg t)]
  unfold radiusWeight radiusLaw observationLaw
  rw [integral_prod_mul _ (fun u => φ (u - t)), integral_sub_right_eq_self, h.time.integral,
    h.label.mass, mul_one, ENNReal.ofReal_one]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Joint physical law for the log-radii, time and auxiliary experiment. -/
def physicalLaw (a b : ℝ) (φ : ℝ → ℝ) (χ : ℝ × ℝ → ℝ) (t : ℝ) (μ : Measure Ω) :
    Measure (((ℝ × ℝ) × ℝ) × Ω) := (testedRadii a b φ χ t).prod μ

theorem PhysicalDensity.probability (h : PhysicalDensity φ χ a b B) (t : ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (physicalLaw a b φ χ t μ) := by
  have := h.radii_probability t
  unfold physicalLaw
  infer_instance

/-- The expectation under the physical law is exactly the angle-averaged
compact time and radius test. -/
theorem PhysicalDensity.integral (h : PhysicalDensity φ χ a b B) {t η : ℝ}
    {β : Ω → ℝ} {U : ℝ × ℝ → ℝ → ℝ}
    (hi : Integrable (fun z => U (logRadii z.1) (η * β z.2)) (physicalLaw a b φ χ t μ)) :
    (∫ z, U (logRadii z.1) (η * β z.2) ∂physicalLaw a b φ χ t μ) =
      radiusTest a b φ χ (physicalAngle μ β U η) t := by
  have := h.radii_probability t
  unfold physicalLaw at *
  rw [integral_prod _ hi, testedRadii]
  have hm : Measurable (fun z => ENNReal.ofReal (radiusWeight φ χ t z)) := by
    have h₁ := h.label.measurable
    have h₂ := h.time.smooth.continuous.measurable
    unfold radiusWeight
    fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [h.nonneg t] with z hz
  rw [ENNReal.toReal_ofReal hz, smul_eq_mul]
  unfold radiusWeight physicalAngle
  ring

end UniqueCFT.Selection
end
