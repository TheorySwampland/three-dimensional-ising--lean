module

public import UniqueCFT.Lattice.Report.Projection

/-! The finite report density is the exact conditional mean of the
spin density. Both the bound and the energy are uniform in the alphabet. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory QFTModel.Ising3D
open Entropy (Pattern readPattern)
open scoped Classical

variable {A B : Type*} [Fintype A] [Fintype B] {s t : Finset Site}

/-- Change from an independent pair of spin patterns to their law in
the critical state, including the case of overlapping records. -/
theorem weighted_micro_mean (ν : CriticalState) (s t : Finset Site)
    (f : Pattern s × Pattern t → ℝ) :
    ((microscopic ν s).pair (microscopic ν t)).mean
        (fun z => f z * kernel ν s t z) =
      ∫ σ, f (readPattern s σ, readPattern t σ) ∂ν.val.toMeasure := by
  rw [Mixing.pattern_pair_integral ν.val s t (fun y x => f (x, y)), Finset.sum_comm]
  rw [Law.mean, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [mul_comm (f _) _, ← mul_assoc]
  exact congrArg (· * f (x, y)) (congrFun (congrFun (kernel_weighted ν s t) x) y)

namespace Instrument

variable (ν : CriticalState) (T : Pattern s → Law A) (S : Pattern t → Law B)

theorem observed_onPattern :
    observedDensity ν (onPattern T) (onPattern S) =
      ((microscopic ν s).pair (microscopic ν t)).prediction (separate T S)
        (Report.kernel ν s t) := by
  funext z
  rw [observedDensity, law_onPattern, law_onPattern,
    div_eq_iff (mul_pos (Law.positive _ _) (Law.positive _ _)).ne', mul_comm]
  have h := ((microscopic ν s).pair (microscopic ν t)).posterior_mean
    (separate T S) z (Report.kernel ν s t)
  rw [weighted_micro_mean ν s t (fun x => (separate T S x).mass z)] at h
  have hb : ((microscopic ν s).pair (microscopic ν t)).bind (separate T S) =
      ((microscopic ν s).bind T).pair ((microscopic ν t).bind S) := Law.pair_bind _ _ T S
  rw [hb] at h
  exact h.symm

theorem observed_onPattern_le {C : ℝ} (h : ∀ z, |Report.kernel ν s t z| ≤ C) (z : A × B) :
    |observedDensity ν (onPattern T) (onPattern S) z| ≤ C := by
  rw [observed_onPattern]
  exact Law.abs_mean_bound _ h

def observedEnergy (ν : CriticalState) (P : Instrument A) (Q : Instrument B) : ℝ :=
  ((P.law ν.val).pair (Q.law ν.val)).energy (observedDensity ν P Q)

theorem observedEnergy_nonneg (P : Instrument A) (Q : Instrument B) :
    0 ≤ observedEnergy ν P Q := Law.energy_nonneg _ _

theorem observedEnergy_le {C : ℝ} (h : ∀ z, |Report.kernel ν s t z| ≤ C) :
    observedEnergy ν (onPattern T) (onPattern S) ≤ C ^ 2 :=
  Law.energy_le _ (observed_onPattern_le ν T S h)

end Instrument
end UniqueCFT.Report
end
