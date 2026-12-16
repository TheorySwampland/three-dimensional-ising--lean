module

public import UniqueCFT.Conformal.Probe.Pullback
public import UniqueCFT.Conformal.Probe.Path
import Mathlib.Tactic.FunProp

/-! Square integrability on the product of exterior data, positions and
test parameters from a separate pullback in each parameter fiber. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory Filter

variable {Y W : Type*} [MeasurableSpace Y] [MeasurableSpace W]
  {μ : Measure Y} {ν : Measure W} [SFinite μ] [IsFiniteMeasure ν]

theorem memLp_of_slices {V : Y × W → ℝ} {D : ℝ}
    (hV : Measurable V)
    (h : ∀ᵐ w ∂ν, MemLp (fun y => V (y, w)) 2 μ ∧ (∫ y, V (y, w) ^ 2 ∂μ) ≤ D) :
    MemLp V 2 (μ.prod ν) := by
  have hm : Measurable (fun z => V z ^ 2) := hV.pow_const _
  refine (memLp_two_iff_integrable_sq hV.aestronglyMeasurable).mpr
    ((integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩)
  · exact h.mono fun w hw => hw.1.integrable_sq
  · apply Integrable.of_bound
      hm.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable D
    filter_upwards [h] with w hw
    simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ)),
      abs_of_nonneg (integral_nonneg fun y => sq_nonneg (V (y, w)))]
    exact hw.2

theorem square_of_slices {Z : Type*} [MeasurableSpace Z] {V : Y × W → ℝ}
    {F : W → Z → ℝ} {D J : ℝ} {T : W → Y → Z} {κ : W → Measure Z}
    (hV : Measurable V)
    (h : ∀ᵐ w ∂ν, Pullback μ (κ w) (T w) J ∧ MemLp (F w) 2 (κ w) ∧
      (∫ z, F w z ^ 2 ∂κ w) ≤ D ∧ ∀ y, V (y, w) = F w (T w y)) :
    MemLp V 2 (μ.prod ν) ∧
      ∀ᵐ w ∂ν, (∫ y, V (y, w) ^ 2 ∂μ) ≤ J * D := by
  have he : ∀ᵐ w ∂ν, MemLp (fun y => V (y, w)) 2 μ ∧
      (∫ y, V (y, w) ^ 2 ∂μ) ≤ J * D := by
    filter_upwards [h] with w hw
    obtain ⟨hp, hf, hc, hVw⟩ := hw
    obtain ⟨hi, hb⟩ := hp.square hf
    simp_rw [hVw]
    exact ⟨hi, hb.trans (mul_le_mul_of_nonneg_left hc hp.nonneg)⟩
  exact ⟨memLp_of_slices hV he, he.mono fun _ hw => hw.2⟩

variable {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype I]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]

/-- Joint measurability before excluding the bad configurations. -/
theorem measurable_sample (h : ℝ) (e : I → X)
    {v : ℝ → X → I → ℝ} {f : Y → X → ℝ} {α : Y → ℝ → X}
    (mv : ∀ i, Measurable fun z : ℝ × X => v z.1 z.2 i)
    (mf : Measurable fun z : Y × X => f z.1 z.2)
    (mα : Measurable fun z : Y × ℝ => α z.1 z.2) :
    Measurable (fun z : Y × (ℝ × X) => sample h e v (f z.1) (α z.1) z.2) := by
  let u (z : Y × (ℝ × X)) := α z.1 z.2.1 - z.2.2
  have hu : Measurable u :=
    (mα.comp (measurable_fst.prodMk measurable_snd.fst)).sub measurable_snd.snd
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  have h₁ : Measurable (fun z : Y × (ℝ × X) => v z.2.1 (u z) i) :=
    (mv i).comp (measurable_snd.fst.prodMk hu)
  have h₂ : Measurable (fun z : Y × (ℝ × X) => f z.1 (u z + h • e i)) :=
    mf.comp (measurable_fst.prodMk (hu.add measurable_const))
  have h₃ : Measurable (fun z : Y × (ℝ × X) => f z.1 (u z - h • e i)) :=
    mf.comp (measurable_fst.prodMk (hu.sub measurable_const))
  exact h₁.mul ((h₂.sub h₃).div_const _)

end UniqueCFT.Probe
end
