module

public import UniqueCFT.Selection.Loop.RelabelLaw
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.Ring

/-! Convert outer and inner physical radii to total and active
radius. Two shears and a factor of one half give the Jacobian. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop.Splice

open Real MeasureTheory Set Filter
open scoped ENNReal

def pair (z : ℝ × ℝ) := (z.2 + (z.1-z.2)/2,(z.1-z.2)/2)

theorem measurable_pair : Measurable pair := by unfold pair; fun_prop

theorem pair_map : Measure.map pair volume = ENNReal.ofReal 2 • volume := by
  let v := (volume : Measure ℝ)
  let f := fun z : ℝ × ℝ => (z.2,z.1-z.2)
  let g := Prod.map (id : ℝ → ℝ) (fun r => r * (2:ℝ)⁻¹)
  let h := fun z : ℝ × ℝ => (z.1+z.2,z.2)
  have hf : MeasurePreserving f (v.prod v) (v.prod v) := measurePreserving_prod_sub_swap v v
  have hh : MeasurePreserving h (v.prod v) (v.prod v) := measurePreserving_add_prod v v
  have hg : Measurable g := measurable_id.prodMap (measurable_id'.mul_const _)
  have he : pair = h ∘ g ∘ f := by
    funext z
    simp only [pair,h,g,f,Function.comp_apply,Prod.map,id_eq,div_eq_mul_inv]
  change Measure.map pair (v.prod v) = ENNReal.ofReal 2 • v.prod v
  rw [he,←Measure.map_map hh.measurable (hg.comp hf.measurable),
    ←Measure.map_map hg hf.measurable,hf.map_eq]
  have hc : Measure.map (fun r => r * (2:ℝ)⁻¹) v = ENNReal.ofReal 2 • v := by
    rw [show v = volume by rfl,Real.map_volume_mul_right (by norm_num : (2:ℝ)⁻¹ ≠ 0)]
    norm_num
  unfold g
  rw [←Measure.map_prod_map _ _ measurable_id (measurable_id'.mul_const _),
    Measure.map_id,hc,Measure.prod_smul_right,Measure.map_smul _ hh.measurable.aemeasurable,
    hh.map_eq]

end UniqueCFT.Selection.Loop.Splice
end
