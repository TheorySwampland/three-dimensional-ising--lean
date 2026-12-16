module

public import UniqueCFT.Lattice.Report.Processing
import Mathlib.Tactic.Ring

/-! A conditional independence defect on actual spin records is exactly
the label average of within-label deviations of the density. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Instrument

open MeasureTheory QFTModel.Ising3D
open Entropy (Pattern cylinder readPattern measurableSet_cylinder)
open scoped Classical

variable {A : Type*} [Fintype A] {s t : Finset Site}
  (ν : CriticalState) (T : Pattern s → Law A)

theorem given_onPattern : (onPattern T).given ν s = T := by
  funext x
  ext a
  apply mul_left_cancel₀ ((microscopic ν s).positive x).ne'
  rw [given_mass]
  rw [setIntegral_congr_fun (measurableSet_cylinder x)
    (f := fun σ => ((onPattern T).kernel σ).mass a) (g := fun _ => (T x).mass a)
    (fun _ hx => congrArg (fun y => (T y).mass a) hx), setIntegral_const]
  rfl

theorem between_onPattern (x : Pattern s) (a : A) (y : Pattern t) :
    (onPattern T).between ν x a y =
      ((microscopic ν s).bind T).mass a *
        (((microscopic ν s).posterior T a).mass x *
          ((microscopic ν t).mass y * Report.kernel ν s t (x, y))) := by
  rw [between, setIntegral_congr_fun
    ((measurableSet_cylinder x).inter (measurableSet_cylinder y))
    (f := fun σ => ((onPattern T).kernel σ).mass a) (g := fun _ => (T x).mass a)
    (fun _ hx => congrArg (fun z => (T z).mass a) hx.1),
    setIntegral_const, smul_eq_mul, ← mul_assoc, Law.posterior_mass,
    mul_div_cancel₀ _ (((microscopic ν s).bind T).positive a).ne']
  have hp := congrFun (congrFun (kernel_weighted ν s t) x) y
  change Entropy.Transfer.pair ν.val s t x y * _ = _
  rw [← hp, weighted]
  ring

/-- Integrate out the inner record but keep the reported letter. -/
theorem jointPattern_onPattern (a : A) (y : Pattern t) :
    (onPattern T).jointPattern ν a y =
      ((microscopic ν s).bind T).mass a * ((microscopic ν t).mass y *
        ((microscopic ν s).posterior T a).mean (fun x => Report.kernel ν s t (x, y))) := by
  rw [jointPattern, ← sum_cylinder_inter ν s y (((onPattern T).locality a).integrable ν.val)]
  change ∑ x, (onPattern T).between ν x a y = _
  simp only [between_onPattern, Law.mean, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem spinDefect_onPattern (t : Finset Site) :
    spinDefect ν (onPattern T) s t =
      ((microscopic ν s).bind T).mean
        (loss (microscopic ν s) (microscopic ν t) T (Report.kernel ν s t)) := by
  rw [spinDefect, given_onPattern, defect]
  conv_lhs =>
    arg 2
    ext x
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, loss, Law.mean, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Law.mean, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [between_onPattern, jointPattern_onPattern]
  let p := (microscopic ν s).posterior T a
  let w := ((microscopic ν s).bind T).mass a
  let q := (microscopic ν t).mass y
  let f := fun x => Report.kernel ν s t (x, y)
  change |w * (p.mass x * (q * f x)) - p.mass x * (w * (q * p.mean f))| =
    w * (q * (p.mass x * |f x - p.mean f|))
  rw [show w * (p.mass x * (q * f x)) - p.mass x * (w * (q * p.mean f)) =
    w * (q * (p.mass x * (f x - p.mean f))) by ring]
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (((microscopic ν s).bind T).positive a),
    abs_of_pos ((microscopic ν t).positive y), abs_of_pos (p.positive x)]

end UniqueCFT.Report.Instrument
end
