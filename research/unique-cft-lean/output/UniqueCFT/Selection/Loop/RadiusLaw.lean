module

public import UniqueCFT.Selection.Loop.RelabelLaw
public import UniqueCFT.Selection.Loop.Shift
public import UniqueCFT.Selection.Kernel.Measure

/-! Projection to one physical log-radius. Each label only translates
the compact time law by a bounded amount. The same centered exponential
law dominates every such translate, even after adjoining the angle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Filter Set Real
open scoped ENNReal

variable {α A s C a b B : ℝ} {φ : ℝ → ℝ} {χ : ℝ × ℝ → ℝ}

theorem shift_map_le (hα : 0 < α) (hC : 0 ≤ C) (hd : ∀ v, |φ v| ≤ C * timeKernel α v)
    (hs : |s| ≤ A) (t : ℝ) :
    (shiftLaw φ t).map (fun u => u + s) ≤
      ENNReal.ofReal (C * exp (α * A)) • shiftLaw (timeKernel α) t := by
  have hm : Measurable (fun u => ENNReal.ofReal (timeKernel α (u-t))) :=
    ((measurable_kernel α).comp (measurable_id'.sub_const t)).ennreal_ofReal
  have h₁ := measurePreserving_add_right (volume : Measure ℝ) s
  apply Measure.le_iff.mpr
  intro U hU
  rw [shiftLaw, shiftLaw, Measure.map_apply h₁.measurable hU, ← withDensity_smul _ hm,
    withDensity_apply _ (h₁.measurable hU), withDensity_apply _ hU,
    ← h₁.setLIntegral_comp_preimage hU (hm.const_smul (ENNReal.ofReal (C * exp (α * A))))]
  apply lintegral_mono
  intro u
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (mul_nonneg hC (exp_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  have hk := kernel_shift hα hs (u + s - t)
  rw [show u+s-t-s = u-t by ring] at hk
  rw [mul_assoc]
  exact ((le_abs_self _).trans (hd _)).trans (mul_le_mul_of_nonneg_left hk hC)

theorem radii_map_le (h : PhysicalDensity φ χ a b B) (hα : 0 < α)
    (hC : 0 ≤ C) (hd : ∀ v, |φ v| ≤ C * timeKernel α v)
    {x : ℝ × ℝ → ℝ} (hm : Measurable x) (hx : ∀ᵐ z ∂labelLaw a b χ, |x z| ≤ A)
    (t : ℝ) :
    (testedRadii a b φ χ t).map (fun z => z.2 + x z.1) ≤
      ENNReal.ofReal (C * exp (α * A)) • shiftLaw (timeKernel α) t := by
  have := shift_probability h t
  have := h.label.probability h.label_nonneg
  have hf : Measurable (fun z : (ℝ × ℝ) × ℝ => z.2 + x z.1) :=
    measurable_snd.add (hm.comp measurable_fst)
  apply Measure.le_iff.mpr
  intro U hU
  rw [tested_prod h, Measure.map_apply hf hU, Measure.prod_apply (hf hU)]
  refine (lintegral_mono_ae ?_).trans_eq (lintegral_const _ |>.trans (by rw [measure_univ,mul_one]))
  filter_upwards [hx] with z hz
  have he := Measure.le_iff.mp (shift_map_le hα hC hd hz t) U hU
  rw [Measure.map_apply (measurable_id'.add_const _) hU] at he
  exact he

theorem physical_map_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (h : PhysicalDensity φ χ a b B) (hα : 0 < α)
    (hC : 0 ≤ C) (hd : ∀ v, |φ v| ≤ C * timeKernel α v)
    {x : ℝ × ℝ → ℝ} (hm : Measurable x) (hx : ∀ᵐ z ∂labelLaw a b χ, |x z| ≤ A)
    (t : ℝ) :
    (physicalLaw a b φ χ t μ).map (fun z => (z.1.2 + x z.1.1,z.2)) ≤
      ENNReal.ofReal (C * exp (α * A)) • (shiftLaw (timeKernel α) t).prod μ := by
  have := h.radii_probability t
  have hf : Measurable (fun z : (ℝ × ℝ) × ℝ => z.2 + x z.1) :=
    measurable_snd.add (hm.comp measurable_fst)
  rw [physicalLaw, show (fun z : AngularProbe.Sample Ω => (z.1.2 + x z.1.1,z.2)) =
    Prod.map (fun z => z.2 + x z.1) id from rfl, ← Measure.map_prod_map _ _ hf measurable_id,
    Measure.map_id, ← Measure.prod_smul_left]
  exact Measure.prod_mono (radii_map_le h hα hC hd hm hx t) le_rfl

theorem centered_law (α t : ℝ) :
    (shiftLaw (timeKernel α) t).map (fun u => u-t) = timeMeasure α := by
  have he : MeasurePreserving (fun u => u - t) (volume : Measure ℝ) volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-t)
  ext U hU
  rw [shiftLaw, timeMeasure, Measure.map_apply he.measurable hU,
    withDensity_apply _ (he.measurable hU), withDensity_apply _ hU]
  exact he.setLIntegral_comp_preimage hU (measurable_kernel α).ennreal_ofReal

theorem centered_map_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (h : PhysicalDensity φ χ a b B) (hα : 0 < α)
    (hC : 0 ≤ C) (hd : ∀ v, |φ v| ≤ C * timeKernel α v)
    {x : ℝ × ℝ → ℝ} (hm : Measurable x) (hx : ∀ᵐ z ∂labelLaw a b χ, |x z| ≤ A)
    (t : ℝ) :
    (physicalLaw a b φ χ t μ).map (fun z => (z.1.2 + x z.1.1 - t,z.2)) ≤
      ENNReal.ofReal (C * exp (α * A)) • (timeMeasure α).prod μ := by
  have hf : Measurable (fun z : AngularProbe.Sample Ω => (z.1.2 + x z.1.1,z.2)) :=
    (measurable_fst.snd.add (hm.comp measurable_fst.fst)).prodMk measurable_snd
  have hg : Measurable (fun u : ℝ => u - t) := measurable_id'.sub_const t
  have hu := Measure.map_mono (physical_map_le μ h hα hC hd hm hx t)
    (hg.prodMap (measurable_id (α := Ω)))
  rw [Measure.map_map (hg.prodMap measurable_id) hf,
    Measure.map_smul _ (hg.prodMap measurable_id).aemeasurable,
    ← Measure.map_prod_map _ _ hg measurable_id, centered_law, Measure.map_id] at hu
  exact hu

end UniqueCFT.Selection.Loop
end
