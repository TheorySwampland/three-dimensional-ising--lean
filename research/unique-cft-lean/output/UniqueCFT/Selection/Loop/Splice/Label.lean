module

public import UniqueCFT.Selection.Loop.RelabelLaw
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.Ring

/-! Centering the log-radii uniformly in the mesh. At each time
offset the sample law is an ordinary translate of a bounded density. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop.Splice

open Real MeasureTheory Set Filter
open scoped ENNReal

variable {φ : ℝ → ℝ} {χ : ℝ × ℝ → ℝ} {a b B D : ℝ}

theorem flat (h : LabelTest χ a b B) :
    ∃ D : ℝ, 0 ≤ D ∧ labelLaw a b χ ≤ ENNReal.ofReal D • volume := by
  let c := (b-a)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (sub_nonneg.mpr h.width.le)
  have hf : uniformLabel a b ≤ ENNReal.ofReal c • volume := by
    rw [uniformLabel,show c = (b-a)⁻¹ by rfl, ENNReal.ofReal_inv_of_pos (sub_pos.mpr h.width)]
    exact Measure.le_iff.mpr fun s _ => mul_le_mul_right (Measure.restrict_le_self s) _
  have he := Measure.prod_mono hf hf
  rw [Measure.prod_smul_left,Measure.prod_smul_right] at he
  refine ⟨B*(c*c),mul_nonneg h.nonneg (mul_nonneg hc hc), (label_upper h).trans ?_⟩
  rw [ENNReal.ofReal_mul h.nonneg,ENNReal.ofReal_mul hc,←smul_smul,←smul_smul]
  exact Measure.le_iff.mpr fun s hs => mul_le_mul_right (Measure.le_iff.mp he s hs) _

def centered (t : ℝ) (z : (ℝ × ℝ) × ℝ) := ((logRadii z).1-t,(logRadii z).2-t)

theorem measurable_centered (t : ℝ) : Measurable (centered t) := by
  unfold centered logRadii
  fun_prop

theorem center_map (h : PhysicalDensity φ χ a b B)
    (hd : labelLaw a b χ ≤ ENNReal.ofReal D • volume) (t : ℝ) :
    (testedRadii a b φ χ t).map (centered t) ≤ ENNReal.ofReal D • volume := by
  have := shift_probability h t
  have := h.label.probability h.label_nonneg
  apply Measure.le_iff.mpr
  intro U hU
  rw [tested_prod h,Measure.map_apply (measurable_centered t) hU,
    Measure.prod_apply_symm (measurable_centered t hU)]
  refine (lintegral_mono ?_).trans_eq (lintegral_const _ |>.trans (by rw [measure_univ,mul_one]))
  intro u
  change labelLaw a b χ ((fun x => (x,u)) ⁻¹' (centered t ⁻¹' U)) ≤ _
  let f := fun x : ℝ => u-t+x
  have hf : MeasurePreserving f volume volume := measurePreserving_add_left _ (u-t)
  have he : MeasurePreserving (Prod.map f f) volume volume := by
    refine ⟨hf.measurable.prodMap hf.measurable,?_⟩
    change Measure.map (Prod.map f f) ((volume : Measure ℝ).prod volume) =
      (volume : Measure ℝ).prod volume
    rw [← Measure.map_prod_map _ _ hf.measurable hf.measurable,hf.map_eq]
  have hh := Measure.map_mono hd he.measurable
  rw [Measure.map_smul _ he.measurable.aemeasurable,he.map_eq] at hh
  have hi := Measure.le_iff.mp hh U hU
  rw [Measure.map_apply he.measurable hU] at hi
  refine le_trans (le_of_eq ?_) hi
  congr 1
  ext z
  simp only [mem_preimage,centered,logRadii]
  rw [show u+z.1-t = u-t+z.1 by ring,show u+z.2-t = u-t+z.2 by ring]
  rfl

end UniqueCFT.Selection.Loop.Splice
end
