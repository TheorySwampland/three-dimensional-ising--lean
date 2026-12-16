module

public import UniqueCFT.Lattice.Inner.Polygon.Endpoint
public import UniqueCFT.Lattice.Loop.Time
import Mathlib.MeasureTheory.Integral.Prod

/-! Integration in time and label for the polygon endpoint inequality.
Only a one-sided bound on the corrected entropy increment is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Loop QFTModel.Ising3D

namespace PolygonLabel

variable {ν : CriticalState} {n : ℕ} {D v α t : ℝ} {Y : ℝ → ℝ}

theorem smoothed_charge (hD : ∀ s, pairLog (planeEntropy ν) s ≤ D)
    (hn : 256 ≤ n) (hv : 0 < v) (hl : v ^ (-(8:ℝ)) ≤ (n:ℝ))
    (hα : 0 < α) (hy : Weighted α Y t)
    (hb : ∀ s, max (endpointChange ν n v (exp s)) 0 ≤ Y s) :
    let m := (timeMeasure α).prod uniform.law.toMeasure
    Integrable (sampledDerivative ν n v t) m ∧
      (n:ℝ) * v * (∫ z, sampledDerivative ν n v t z ∂m) ≤
        16 * smooth α Y t + 16 * D := by
  have : IsProbabilityMeasure (timeMeasure α) := timeMeasure.probability hα
  have hp : 0 < (n:ℝ) * v := mul_pos (Nat.cast_pos.mpr (by omega)) hv
  have hm := (sample_measurable ν hn hv hl hα t).aestronglyMeasurable
  have hi := (timeMeasure.integrable_iff hα (fun s => Y (t+s))).mpr hy
  have hu := (hi.const_mul 16).add (integrable_const (16*D))
  have hj (s : ℝ) : (n:ℝ) * v * (∫ x, sampledDerivative ν n v t (s,x)
      ∂uniform.law.toMeasure) ≤ 16 * Y (t+s) + 16 * D :=
    (charge_average hD hn hv hl (exp_pos (t+s))).2.trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (hb _) (by norm_num)) _)
  have hk : Integrable (sampledDerivative ν n v t)
      ((timeMeasure α).prod uniform.law.toMeasure) := by
    apply (integrable_prod_iff hm).mpr
    refine ⟨Eventually.of_forall fun s => (charge_average hD hn hv hl (exp_pos (t+s))).1, ?_⟩
    refine (hu.div_const ((n:ℝ) * v)).mono_nonneg hm.norm.integral_prod_right'
      (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
    filter_upwards with s
    have he : ∀ᵐ x ∂uniform.law.toMeasure,
        ‖sampledDerivative ν n v t (s,x)‖ = sampledDerivative ν n v t (s,x) := by
      filter_upwards [uniform.support] with x hx
      exact Real.norm_of_nonneg (charge_nonneg ν hn hv hl (exp_pos (t+s)) hx)
    exact (integral_congr_ae he).le.trans ((le_div_iff₀' hp).mpr (hj s))
  refine ⟨hk, ?_⟩
  have h := integral_mono (hk.integral_prod_left.const_mul ((n:ℝ) * v)) hu hj
  rw [integral_const_mul,integral_add' (hi.const_mul 16) (integrable_const _),
    integral_const_mul, timeMeasure.smooth hα, integral_const,probReal_univ,one_smul] at h
  rw [integral_prod _ hk]
  exact h

end PolygonLabel

end UniqueCFT.Selection.FiniteArm
end
