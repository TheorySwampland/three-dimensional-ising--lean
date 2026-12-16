module

public import UniqueCFT.Selection.PotentialLaw
public import UniqueCFT.Selection.PotentialWingCost
import Mathlib.Tactic.Linarith

/-! The physical test law in the normalized angular coordinate.
The auxiliary sample may carry arbitrary extra information, provided
its angle marginal has a bounded density on the fixed inner band. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set
open scoped Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A bounded angle marginal on the normalized band [1/4,1/3]. -/
structure AngleWindow (μ : Measure Ω) (β : Ω → ℝ) (f : ℝ → ℝ) (C : ℝ) : Prop where
  sample : Measurable β
  density : Measurable f
  nonneg : ∀ u, 0 ≤ f u
  bounded : ∀ u, f u ≤ C
  support : ∀ u, f u ≠ 0 → u ∈ Icc (1 / 4 : ℝ) (1 / 3)
  map : μ.map β = (volume.restrict (Ioc (0 : ℝ) 1)).withDensity (fun u => ENNReal.ofReal (f u))

/-- Uniform sampling on the fixed angle band is one admissible law. -/
theorem AngleWindow.uniform : AngleWindow (uniformLabel (1 / 4) (1 / 3)) id
    ((Icc (1 / 4 : ℝ) (1 / 3)).indicator (fun _ => (12 : ℝ))) 12 := by
  let s := Icc (1 / 4 : ℝ) (1 / 3)
  refine ⟨measurable_id, measurable_const.indicator measurableSet_Icc, ?_, ?_, ?_, ?_⟩
  · exact fun _ => indicator_nonneg (fun _ _ => by norm_num) _
  · intro x
    by_cases hx : x ∈ s
    · exact (indicator_of_mem hx _).le
    · rw [indicator_of_notMem hx]
      norm_num
  · exact fun _ h => by_contra fun h' => h (indicator_of_notMem h' _)
  · have he : (fun u => ENNReal.ofReal (s.indicator (fun _ => (12 : ℝ)) u)) =
        s.indicator (fun _ => ENNReal.ofReal (12 : ℝ)) := by
      funext x
      by_cases hx : x ∈ s <;> simp [hx]
    have hs : s ⊆ Ioc (0 : ℝ) 1 := fun _ hx =>
      ⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2.trans (by norm_num)⟩
    rw [Measure.map_id, he, withDensity_indicator measurableSet_Icc, withDensity_const,
      Measure.restrict_restrict_of_subset hs, uniformLabel,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 3 - 1 / 4)]
    norm_num [s]

variable {μ : Measure Ω} {β : Ω → ℝ} {φ f : ℝ → ℝ} {χ : ℝ × ℝ → ℝ}
  {C p a b B : ℝ}

theorem AngleWindow.cap (h : AngleWindow μ β f C) : 0 ≤ C :=
  (h.nonneg 0).trans (h.bounded 0)

theorem AngleWindow.band (h : AngleWindow μ β f C) :
    ∀ᵐ w ∂μ, β w ∈ Icc (1 / 4 : ℝ) (1 / 3) := by
  apply (ae_map_iff h.sample.aemeasurable measurableSet_Icc).mp
  rw [h.map, ae_withDensity_iff h.density.ennreal_ofReal]
  exact Eventually.of_forall fun u hu => h.support u (fun he => hu (by rw [he, ENNReal.ofReal_zero]))

/-- The work density absorbs every bounded angle marginal on this band. -/
theorem AngleWindow.dominated (h : AngleWindow μ β f C) (hp : 0 < p) (hp' : p ≤ 1 / 2)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    f u ≤ (2 * C / p) * workDensity p u := by
  have hC := h.cap
  by_cases he : f u = 0
  · rw [he]
    exact mul_nonneg (by positivity)
      (workDensity.dominates hp (by linarith only [hp']) hu.1.le).1
  have hh := h.support u he
  have hl := workDensity.half_lower hp hp'
    (show u ∈ Ioc (0 : ℝ) (1 / 2) from ⟨hu.1, by linarith only [hh.2]⟩)
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left hl hC,
    mul_le_mul_of_nonneg_right (h.bounded u) hp.le]

/-- Projection to the common angle, label and time space. -/
def motionProjection (β : Ω → ℝ) (z : ((ℝ × ℝ) × ℝ) × Ω) : MotionPoint := (β z.2, z.1)

/-- Weight of all three coordinates under the compact test. -/
def observationWeight (f φ : ℝ → ℝ) (χ : ℝ × ℝ → ℝ) (t : ℝ) (z : MotionPoint) :=
  f z.1 * radiusWeight φ χ t z.2

theorem AngleWindow.projection (h : AngleWindow μ β f C) : Measurable (motionProjection β) :=
  (h.sample.comp measurable_snd).prodMk measurable_fst

theorem AngleWindow.weight_measurable (h : AngleWindow μ β f C)
    (hd : PhysicalDensity φ χ a b B) (t : ℝ) : Measurable (observationWeight f φ χ t) := by
  have h₀ := h.density
  have h₁ := hd.label.measurable
  have h₂ := hd.time.smooth.continuous.measurable
  unfold observationWeight radiusWeight
  fun_prop

/-- Exact pushforward of the joint experiment to the reference measure. -/
theorem AngleWindow.pushforward [IsProbabilityMeasure μ] (h : AngleWindow μ β f C)
    (hd : PhysicalDensity φ χ a b B) (t : ℝ) :
    (physicalLaw a b φ χ t μ).map (motionProjection β) =
      (motionLaw a b).withDensity (fun z => ENNReal.ofReal (observationWeight f φ χ t z)) := by
  have := labelSquare.probability hd.label.width
  have : SFinite (radiusLaw a b) := by unfold radiusLaw observationLaw; infer_instance
  have := hd.radii_probability t
  have hm : Measurable (radiusWeight φ χ t) := by
    have h₁ := hd.label.measurable
    have h₂ := hd.time.smooth.continuous.measurable
    unfold radiusWeight
    fun_prop
  rw [show motionProjection β = Prod.map β id ∘ Prod.swap from rfl,
    physicalLaw, ← Measure.map_map (h.sample.prodMap measurable_id) measurable_swap,
    Measure.prod_swap, ← Measure.map_prod_map _ _ h.sample measurable_id, Measure.map_id, h.map,
    testedRadii, prod_withDensity h.density.ennreal_ofReal hm.ennreal_ofReal, motionLaw]
  simp only [observationWeight, ENNReal.ofReal_mul (h.nonneg _)]

end UniqueCFT.Selection
end
