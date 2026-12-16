module

public import UniqueCFT.Selection.Loop.Marginal
import Mathlib.MeasureTheory.Group.Prod

/-! The physical joint density in coordinates (sum, active radius).
An upper bound in the original log square suffices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop.Anchor

open Real MeasureTheory Set Filter
open scoped ENNReal

def transfer (z : ℝ × ℝ) := (exp z.1 + exp z.2,exp z.2)

theorem measurable_transfer : Measurable transfer := by unfold transfer; fun_prop

variable {a b B : ℝ} {χ : ℝ × ℝ → ℝ}

private theorem single (h : a < b) :
    Measure.map exp (uniformLabel a b) ≤
      ENNReal.ofReal ((b-a)⁻¹ * (exp a)⁻¹) • volume := by
  rw [uniformLabel, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    Measure.map_smul _ measurable_exp.aemeasurable, ENNReal.ofReal_mul
      (inv_nonneg.mpr (sub_nonneg.mpr h.le)),
    ENNReal.ofReal_inv_of_pos (sub_pos.mpr h), ← smul_smul]
  apply Measure.le_iff.mpr
  intro s hs
  rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  apply mul_le_mul_right
  apply (Measure.le_iff.mp (exp_interval h.le) s hs).trans
  rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_right (Measure.restrict_le_self s) _

theorem physical_density (h : LabelTest χ a b B) :
    ∃ C : ℝ, 0 ≤ C ∧
      Measure.map transfer (labelLaw a b χ) ≤ ENNReal.ofReal C • volume := by
  let D := (b-a)⁻¹ * (exp a)⁻¹
  have hd : 0 ≤ D := mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr h.width.le))
    (inv_nonneg.mpr (exp_pos _).le)
  have := uniformLabel.probability h.width
  have he : Measure.map (Prod.map exp exp) (labelSquare a b) ≤
      ENNReal.ofReal D • (ENNReal.ofReal D • (volume.prod volume : Measure (ℝ × ℝ))) := by
    rw [labelSquare,← Measure.map_prod_map _ _ measurable_exp measurable_exp]
    have ht := Measure.prod_mono (single h.width) (single h.width)
    rw [Measure.prod_smul_left,Measure.prod_smul_right] at ht
    exact ht
  let f : ℝ × ℝ → ℝ × ℝ := fun z => (z.1+z.2,z.2)
  have hf : MeasurePreserving f volume volume :=
    measurePreserving_add_prod (volume : Measure ℝ) volume
  refine ⟨B*(D*D),mul_nonneg h.nonneg (mul_nonneg hd hd),?_⟩
  apply (Measure.map_mono (label_upper h) measurable_transfer).trans
  rw [Measure.map_smul _ measurable_transfer.aemeasurable,
    show transfer = f ∘ Prod.map exp exp from rfl,←Measure.map_map hf.measurable
      (measurable_exp.prodMap measurable_exp),
    ENNReal.ofReal_mul h.nonneg,ENNReal.ofReal_mul hd,←smul_smul,←smul_smul]
  have ht := Measure.map_mono he hf.measurable
  rw [Measure.map_smul _ hf.measurable.aemeasurable,Measure.map_smul _ hf.measurable.aemeasurable,
    show (volume.prod volume : Measure (ℝ × ℝ)) = volume by rfl,hf.map_eq] at ht
  exact Measure.le_iff.mpr fun s hs => by
    rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
    exact mul_le_mul_right (Measure.le_iff.mp ht s hs) _

end UniqueCFT.Selection.Loop.Anchor
end
