module

public import UniqueCFT.Entropy.Inner.Saturation.Slope
public import UniqueCFT.Entropy.Inner.Saturation.Dyadic

/-! A measurable family of finite-arm laws and its natural first
moment. The only integrability assumption is on the initial slope. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Saturation

open MeasureTheory Filter
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {d : X → ℝ → ℝ → ℝ} {a b : ℝ}

/-- Measurability of a family can be checked before taking either of
the two limits defining the slope. -/
structure ArmFamily (d : X → ℝ → ℝ → ℝ) : Prop where
  law : ∀ x, ArmLaw (d x) (armSlope (d x))
  measured : ∀ a b, 0 < a → 0 < b → Measurable (fun x => d x a b)

namespace ArmFamily

theorem measurable_limit (h : ArmFamily d) (ha : 0 < a) :
    Measurable (fun x => armLimit (d x) a) := by
  have ht : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  apply measurable_of_tendsto_metrizable (fun j : ℕ =>
    h.measured a ((j:ℝ)+1) ha (by positivity))
  exact tendsto_pi_nhds.mpr fun x => ((h.law x).tendsto_limit ha.le).comp ht

theorem measurable_slope (h : ArmFamily d) : Measurable (fun x => armSlope (d x)) := by
  apply measurable_of_tendsto_metrizable (fun i : ℕ =>
    (h.measurable_limit (show 0 < (2⁻¹:ℝ)^i * 1 by positivity)).div_const ((2⁻¹:ℝ)^i * 1))
  exact tendsto_pi_nhds.mpr fun x => (h.law x).tendsto_slope.comp
    (tendsto_half_length zero_lt_one)

theorem integrable_limit (h : ArmFamily d) (hs : Integrable (fun x => armSlope (d x)) μ)
    (ha : 0 < a) : Integrable (fun x => armLimit (d x) a) μ := by
  refine (hs.const_mul a).mono_nonneg (h.measurable_limit ha).aestronglyMeasurable
    (.of_forall fun x => (h.law x).limit_nonneg ha.le) ?_
  exact .of_forall fun x => (h.law x).limit_le ha.le

theorem integrable_contact (h : ArmFamily d) (hs : Integrable (fun x => armSlope (d x)) μ)
    (ha : 0 < a) (hb : 0 < b) : Integrable (fun x => d x a b) μ := by
  refine (h.integrable_limit hs ha).mono_nonneg (h.measured a b ha hb).aestronglyMeasurable
    (.of_forall fun x => (h.law x).nonneg _ _ ha.le hb.le) ?_
  exact .of_forall fun x => (h.law x).le_limit ha.le hb.le

theorem integrable_secant (h : ArmFamily d) (hs : Integrable (fun x => armSlope (d x)) μ)
    (ha : 0 < a) : Integrable (fun x => armSecant (d x) a) μ :=
  (h.integrable_limit hs ha).div_const a

theorem integrable_equalArm (h : ArmFamily d) (hs : Integrable (fun x => armSlope (d x)) μ)
    (ha : 0 < a) : Integrable (fun x => equalArm (d x) a) μ :=
  (h.integrable_contact hs ha ha).div_const _

end ArmFamily
end UniqueCFT.Entropy.Sweep.Inner.Saturation
end
