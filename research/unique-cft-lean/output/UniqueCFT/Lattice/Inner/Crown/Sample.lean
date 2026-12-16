module

public import UniqueCFT.Lattice.Inner.Crown.Mean
public import UniqueCFT.Lattice.Loop.Time
import Mathlib.MeasureTheory.Integral.Prod

/-! The inradius label is sampled independently of log time. The
smoothed mean controls both integrability and the actual product-law
seam reading appearing in the regular polygon trial. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm.PolygonLabel

open Filter MeasureTheory Set Real QFTModel.Ising3D Loop
open Geometry.Crown

variable (ν : CriticalState) {v α t : ℝ} {n : ℕ}

theorem sample_seam (hn : 256 ≤ n) (hv : 0 < v)
    (hl : v ^ (-(8:ℝ)) ≤ (n:ℝ)) (hα : 0 < α)
    (hw : Weighted α (fun s => meanSeam ν n v (exp s)) t) :
    let T := regularTrial uniform hn hv hl
    Integrable (T.seam ν (cut n) t) (T.law α) ∧
      (∫ z, T.seam ν (cut n) t z ∂T.law α) =
        smooth α (fun s => meanSeam ν n v (exp s)) t := by
  let T := regularTrial uniform hn hv hl
  have : IsProbabilityMeasure (timeMeasure α) := timeMeasure.probability hα
  have he (s : ℝ) : (fun x => T.seam ν (cut n) t (s,x)) =
      labelSeam ν n v (exp (t+s)) :=
    funext fun x => (labelSeam_eq ν n v (exp (t+s)) x).symm
  have hi := (timeMeasure.integrable_iff hα (fun s => meanSeam ν n v (exp (t+s)))).mpr hw
  have hm := trial_seam_measurable ν uniform hn hv hl (cut n) t
  have hj : Integrable (T.seam ν (cut n) t)
      ((timeMeasure α).prod uniform.law.toMeasure) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall fun s => (he s).symm ▸ labelSeam_integrable ν hn v _
    · refine hi.congr (Eventually.of_forall fun s => integral_congr_ae ?_)
      filter_upwards [uniform.support] with x hx
      rw [← Real.norm_of_nonneg (labelSeam_nonneg ν hn hv hl (exp_pos _) hx)]
      exact congrArg (‖·‖) (congrFun (he s) x).symm
  refine ⟨hj,?_⟩
  change (∫ z, T.seam ν (cut n) t z ∂(timeMeasure α).prod uniform.law.toMeasure) = _
  rw [integral_prod _ hj,← timeMeasure.smooth hα]
  exact integral_congr_ae (.of_forall fun s => congrArg
    (fun f => ∫ x, f x ∂uniform.law.toMeasure) (he s))

end UniqueCFT.Selection.FiniteArm.PolygonLabel
end
