module

public import UniqueCFT.Entropy.Loop.Corner.PivotChangeCore
public import UniqueCFT.Entropy.Loop.Corner.PivotMotion
import Mathlib.Tactic.Linarith

/-! Recover the joint graph cost in the central strip from the
integral on the full vertical sweep. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner.Pivot

open Real Set MeasureTheory Filter

variable {s T A M : ℝ}

theorem change (hs : 0 ≤ s) (ht : 4*s < T) (ha : 2*A ≤ T)
    {G : ℂ → ℝ} (hm : Measurable G) (hp : ∀ z, 0 ≤ G z) (hb : ∀ z, G z ≤ M)
    (hi : IntegrableOn G (added T (pivotHeight s T 0) (pivotHeight s T (π/2)))) :
    (∫ x in Ioo (-A) A, ∫ β in Ioo 0 (π/2), G (Complex.mk x (pivotHeight s T β x))) ≤
      4/T * ∫ z in added T (pivotHeight s T 0) (pivotHeight s T (π/2)), G z :=
  change_core hs ht ha (continuousOn_pivotHeight hs T)
    (fun _ hx => strictMonoOn_pivotHeight hs (by linarith only [ht,hs]) hx)
    (fun x _ hβ => hasDerivAt_pivotHeight hs hβ T x) hm hp hb hi

theorem change_time (hs : 0 ≤ s) (ht : 4*s < T) (ha : 2*A ≤ T)
    {clock : ℂ → ℝ} (hc : Measurable clock)
    (he : ∀ x β, |x| < T → β ∈ Ioo 0 (π/2) →
      clock (Complex.mk x (pivotHeight s T β x)) = β)
    {F : ℝ → ℝ → ℝ} (hm : Measurable (Function.uncurry F))
    (hp : ∀ x β, 0 ≤ F x β) (hb : ∀ x β, F x β ≤ M)
    (hi : IntegrableOn (fun z : ℂ => F z.re (clock z))
      (added T (pivotHeight s T 0) (pivotHeight s T (π/2)))) :
    (∫ x in Ioo (-A) A, ∫ β in Ioo 0 (π/2), F x β) ≤
      4/T * ∫ z in added T (pivotHeight s T 0) (pivotHeight s T (π/2)), F z.re (clock z) := by
  refine le_trans (le_of_eq ?_) (change hs ht ha
    (G := fun z => F z.re (clock z)) (hm.comp (Complex.measurable_re.prodMk hc))
    (fun _ => hp _ _) (fun _ => hb _ _) hi)
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx =>
    setIntegral_congr_fun measurableSet_Ioo fun β hβ => ?_
  rw [he x β ((abs_lt.mpr hx).trans_le (by linarith only [hs,ht,ha])) hβ]

end UniqueCFT.Entropy.Sweep.Shoulder.Corner.Pivot
end
