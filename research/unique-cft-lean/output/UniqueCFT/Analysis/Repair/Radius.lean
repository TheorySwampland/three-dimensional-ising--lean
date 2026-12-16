module

public import UniqueCFT.Analysis.Repair.Fraction
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith

/-! Transfer the physical rectangle to the two auxiliary radii and
then to their sum. The exact slice retains both original cutoffs. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RepairRadius

open MeasureTheory Set Filter
open scoped ENNReal Classical

theorem square {δ : ℝ} (hδ : δ ∈ Icc 0 (1/10000)) {F : ℝ → ℝ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    (∫⁻ x in Icc (23/8:ℝ) (25/8), ∫⁻ s in Icc (11/12:ℝ) (13/12), F x s) ≤
      32 * ∫⁻ r in Icc (2:ℝ) 4, ∫⁻ R in Icc (2:ℝ) 4, F (outer δ R r) (small r) := by
  rw [lintegral_lintegral_swap hF.aemeasurable]
  apply (small_pullback (fun s => ∫⁻ x in Icc (23/8:ℝ) (25/8), F x s)).trans
  rw [← lintegral_const_mul' 32 _ (by norm_num)]
  exact setLIntegral_mono' measurableSet_Icc fun r hr =>
    outer_pullback hδ hr (fun x => F x (small r))

private theorem shift {r : ℝ} (hr : r ∈ Icc (2:ℝ) 4) (f : ℝ → ℝ≥0∞) :
    (∫⁻ R in Icc (2:ℝ) 4, f R) =
      ∫⁻ T in Icc (4:ℝ) 8, if T-r ∈ Icc 2 4 then f (T-r) else 0 := by
  have hi : (fun R => R+r) '' Icc (2:ℝ) 4 =
      {T | T-r ∈ Icc 2 4} ∩ Icc (4:ℝ) 8 := by
    ext T
    constructor
    · rintro ⟨R,hR,rfl⟩
      exact ⟨by simpa only [mem_ofPred_eq,add_sub_cancel_right] using hR,
        ⟨by linarith only [hr.1,hR.1],
          by linarith only [hr.2,hR.2]⟩⟩
    rintro ⟨hT,_⟩
    exact ⟨T-r,hT,sub_add_cancel _ _⟩
  have h := lintegral_image_eq_lintegral_abs_deriv_mul
    (s := Icc (2:ℝ) 4) (f := fun R => R+r) (f' := fun _ => 1) measurableSet_Icc
    (fun R _ => ((hasDerivAt_id' R).add_const r).hasDerivWithinAt)
    (fun _ _ _ _ h => add_right_cancel h) (fun T => f (T-r))
  have hs : MeasurableSet {T : ℝ | T-r ∈ Icc 2 4} :=
    measurableSet_Icc.preimage (measurable_id.sub measurable_const)
  rw [hi,← setLIntegral_indicator hs] at h
  simpa only [Set.indicator,mem_ofPred_eq,add_sub_cancel_right,abs_one,ENNReal.ofReal_one,
    one_mul] using h.symm

theorem sum_slice {F : ℝ → ℝ → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∫⁻ r in Icc (2:ℝ) 4, ∫⁻ R in Icc (2:ℝ) 4, F R r) =
      ∫⁻ T in Icc (4:ℝ) 8, ∫⁻ r in Icc (2:ℝ) 4 ∩ {r | T-r ∈ Icc 2 4}, F (T-r) r := by
  let G := fun r T : ℝ => if T-r ∈ Icc 2 4 then F (T-r) r else 0
  have hG : Measurable (Function.uncurry G) :=
    Measurable.ite (measurableSet_Icc.preimage (measurable_snd.sub measurable_fst))
      (hF.comp ((measurable_snd.sub measurable_fst).prodMk measurable_fst)) measurable_const
  calc
    _ = ∫⁻ r in Icc (2:ℝ) 4, ∫⁻ T in Icc (4:ℝ) 8, G r T := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      exact shift hr (fun R => F R r)
    _ = ∫⁻ T in Icc (4:ℝ) 8, ∫⁻ r in Icc (2:ℝ) 4, G r T :=
      lintegral_lintegral_swap hG.aemeasurable
    _ = _ := by
      refine lintegral_congr_ae (.of_forall fun T => ?_)
      have hs : MeasurableSet {r : ℝ | T-r ∈ Icc 2 4} :=
        measurableSet_Icc.preimage (measurable_const.sub measurable_id)
      dsimp only
      rw [inter_comm,← setLIntegral_indicator hs]
      simp only [Set.indicator,mem_ofPred_eq,G]

theorem pullback {δ : ℝ} (hδ : δ ∈ Icc 0 (1/10000)) {F : ℝ → ℝ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    (∫⁻ x in Icc (23/8:ℝ) (25/8), ∫⁻ s in Icc (11/12:ℝ) (13/12), F x s) ≤
      32 * ∫⁻ T in Icc (4:ℝ) 8, ∫⁻ r in Icc (2:ℝ) 4 ∩ {r | T-r ∈ Icc 2 4},
        F (outer δ (T-r) r) (small r) := by
  have h : Measurable (Function.uncurry (fun R r => F (outer δ R r) (small r))) :=
    hF.comp ((measurable_outer δ).prodMk (measurable_small.comp measurable_snd))
  exact (square hδ hF).trans_eq (congrArg ((32:ℝ≥0∞) * ·) (sum_slice h))

end UniqueCFT.Geometry.RepairRadius
end
