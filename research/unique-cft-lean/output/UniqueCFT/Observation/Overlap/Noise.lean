module

public import UniqueCFT.Observation.FiniteDifference.Report
public import UniqueCFT.Observation.MixtureFactor
public import UniqueCFT.Observation.Entropy.Moment

/-! Retain the whole Gaussian noise when deleting the far part of an
input signal. On a common spin-noise coupling one may replace the input
by a different local signal for each reference calculation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open MeasureTheory ProbabilityTheory Observation Observation.Mixture

/-- Transfer a moment bound from a realization of the report to the
report law itself. The realizing map need not be injective. -/
theorem moment_of_realization {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {r : X → Y} {f : Y → ℝ} {p K : ℝ}
    (hr : MeasurePreserving r μ ν) (hf : Measurable f)
    (hh : RpowBound μ (f ∘ r) p K) : RpowBound ν f p K := by
  have hm : Measurable (fun y => f y ^ p) := hf.pow_const _
  refine ⟨(hr.integrable_comp hm.aestronglyMeasurable).mp hh.integrable, ?_⟩
  rw [← hr.map_eq, integral_map hr.aemeasurable hm.aestronglyMeasurable]
  exact hh.integral_le

variable {B E Ω : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype Ω]

/-- Add fresh independent noise coordinates without adding a signal
on those coordinates. -/
def augmented (E : Type*) [NormedAddCommGroup E] (U : Ω → B)
    (σ : Ω) : WithLp 2 (B × E) := WithLp.toLp 2 (U σ, 0)

/-- Joint readout of the retained signal and the fresh pure noise. -/
def joinedReport (U : Ω → B) (z : (Ω × B) × E) : WithLp 2 (B × E) :=
  WithLp.toLp 2 (report U z.1, z.2)

/-- The added noise has likelihood identically one. -/
theorem density_augmented (q : Ω → ℝ) (U : Ω → B) (y : WithLp 2 (B × E)) :
    density q (augmented E U) y = density q U y.ofLp.1 := by
  let L : WithLp 2 (B × E) ≃ₗᵢ[ℝ] WithLp 2 (B × E) := LinearIsometryEquiv.refl ℝ _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Gaussian.kernel_split L]
  change q i * (Gaussian.kernel (U i) y.ofLp.1 * Gaussian.kernel (0 : E) y.ofLp.2) = _
  rw [Gaussian.kernel_zero, mul_one]

variable [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem augmented_moment (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {q : Ω → ℝ} {U : Ω → B} {p K : ℝ}
    (h : RpowBound (stdGaussian B) (density q U) p K) :
    RpowBound (stdGaussian (WithLp 2 (B × E))) (density q (augmented E U)) p K := by
  let L : WithLp 2 (B × E) ≃ₗᵢ[ℝ] WithLp 2 (B × E) := LinearIsometryEquiv.refl ℝ _
  have hm := Gaussian.measurePreserving_split_fst L
  constructor
  · simp_rw [density_augmented]
    exact hm.integrable_comp_of_integrable h.integrable
  · have hf := h.integrable.aestronglyMeasurable
    rw [← hm.map_eq] at hf
    have he := integral_map hm.aemeasurable hf
    rw [hm.map_eq] at he
    simp_rw [density_augmented]
    exact he.symm.trans_le h.integral_le

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- The local signal and the full signal can be evaluated on exactly the
same independent spin and noise coordinates. -/
theorem joinedReport_preserves {q : Ω → ℝ} (hq : ∀ σ, 0 ≤ q σ)
    (hq1 : ∑ σ, q σ = 1) (U : Ω → B) :
    MeasurePreserving (joinedReport (E := E) U)
      (((finiteLaw q).prod (stdGaussian B)).prod (stdGaussian E))
      (densityMeasure (stdGaussian (WithLp 2 (B × E))) (density q (augmented E U))) := by
  let := finiteLaw_probability hq hq1
  let L : WithLp 2 (B × E) ≃ₗᵢ[ℝ] WithLp 2 (B × E) := LinearIsometryEquiv.refl ℝ _
  have hm : MeasurePreserving (MeasurableEquiv.toLp 2 (B × E))
      ((stdGaussian B).prod (stdGaussian E)) (stdGaussian (WithLp 2 (B × E))) :=
    MeasurePreserving.symm (MeasurableEquiv.toLp 2 (B × E)).symm
      (Gaussian.measurePreserving_split L)
  have h := ((MeasurePreserving.id (finiteLaw q)).prod hm).comp
    (measurePreserving_prodAssoc (finiteLaw q) (stdGaussian B) (stdGaussian E))
  have he : joinedReport (E := E) U = fun z =>
      augmented E U z.1.1 + WithLp.toLp 2 (z.1.2, z.2) := by
    funext z
    simp only [joinedReport, augmented, report, ← WithLp.toLp_add, Prod.mk_add_mk, zero_add]
  rw [he]
  exact measurePreserving_report_of_pair q (augmented E U) hq
    (σ := fun z : (Ω × B) × E => z.1.1) (Z := fun z : (Ω × B) × E => WithLp.toLp 2 (z.1.2, z.2)) h

end UniqueCFT.Overlap
end
