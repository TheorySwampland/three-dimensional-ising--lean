module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Slice.Geometry
import Mathlib.Tactic.FinCases

/-! Off the real diameter the order of the inserted label is locally
constant. The corresponding slice is continuous in time and space
together and holomorphic in the complex time variable. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Slice

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTInfra.Foundation.Tube OPE.Buffered.Tube
open UniqueCFT.Diamond.Domain.Magnetic
open Plane (Place)
open scoped Topology

variable {n : ℕ} {Λ : Type*} {i : Fin n} {z : Position n} {r : ℝ}

theorem continuous_displacement :
    Continuous (fun p : ℂ × Place => ![p.1, (p.2 0 : ℂ), (p.2 1 : ℂ)]) := by
  apply continuous_pi
  intro k
  fin_cases k
  · exact continuous_fst
  · exact Complex.continuous_ofReal.comp ((continuous_apply 0).comp continuous_snd)
  · exact Complex.continuous_ofReal.comp ((continuous_apply 1).comp continuous_snd)

theorem differentiable_displacement (y : Place) :
    Differentiable ℂ (fun q : ℂ => ![q, (y 0 : ℂ), (y 1 : ℂ)]) := by
  apply differentiable_pi.mpr
  intro k
  fin_cases k
  · exact differentiable_id
  · exact differentiable_const _
  · exact differentiable_const _

private theorem continuous_placed (b : Bool) (i : Fin n) (z : Position n) :
    Continuous (fun p : ℂ × Place => placed b i z p.1 p.2) := by
  apply continuous_pi
  intro j
  cases j using Fin.succAboveCases (slot b i) with
  | x =>
    simp only [placed, Fin.insertNth_apply_same]
    exact continuous_const.add continuous_displacement
  | p j =>
    simp only [placed, Fin.insertNth_apply_succAbove]
    exact continuous_const

private theorem differentiable_placed (b : Bool) (i : Fin n) (z : Position n) (y : Place) :
    Differentiable ℂ (fun q => placed b i z q y) := by
  apply differentiable_pi.mpr
  intro j
  cases j using Fin.succAboveCases (slot b i) with
  | x =>
    simp only [placed, Fin.insertNth_apply_same]
    exact (differentiable_const _).add (differentiable_displacement y)
  | p j =>
    simp only [placed, Fin.insertNth_apply_succAbove]
    exact differentiable_const _

private theorem order_near {q : ℂ} (hq : q.im ≠ 0) :
    ∀ᶠ w in 𝓝 q, decide (0 < w.im) = decide (0 < q.im) := by
  rcases lt_or_gt_of_ne hq with hn | hp
  · filter_upwards [Complex.continuous_im.continuousAt.eventually_lt continuousAt_const hn]
      with w hw
    simp [not_lt.mpr hw.le, not_lt.mpr hn.le]
  · filter_upwards [continuousAt_const.eventually_lt Complex.continuous_im.continuousAt hp]
      with w hw
    simp [hw, hp]

variable (W : JointDistribution 2 Λ) (l : Fin n → Λ) (a : Λ)

theorem kernel_continuousAt (hm : Admissible i z r) {q : ℂ} (hq : q ∈ Side.offAxis r)
    (y : Place) : ContinuousAt
      (fun p : ℂ × Place => Bridge.kernel W l a i z p.1 p.2) (q,y) := by
  let b := decide (0 < q.im)
  have hd := (point_differentiableOn (Separation.branch W l a i b)).differentiableAt
    ((UniqueCFT.Tube.isOpen_tube _).mem_nhds (hm q hq y))
  refine (hd.continuousAt.comp (f := fun p : ℂ × Place => placed b i z p.1 p.2)
    (x := (q,y)) (continuous_placed b i z).continuousAt).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_fst.tendsto (q,y)).eventually (order_near hq.2)] with p hp
  rw [kernel_apply, hp]
  rfl

theorem kernel_differentiableAt (hm : Admissible i z r) {q : ℂ} (hq : q ∈ Side.offAxis r)
    (y : Place) : DifferentiableAt ℂ (fun w => Bridge.kernel W l a i z w y) q := by
  let b := decide (0 < q.im)
  have hd := (point_differentiableOn (Separation.branch W l a i b)).differentiableAt
    ((UniqueCFT.Tube.isOpen_tube _).mem_nhds (hm q hq y))
  refine (hd.comp q (f := fun w => placed b i z w y)
    (differentiable_placed b i z y q)).congr_of_eventuallyEq ?_
  filter_upwards [order_near hq.2] with w hw
  rw [kernel_apply, hw]
  rfl

#check @continuous_displacement
#print axioms continuous_displacement
#check @differentiable_displacement
#print axioms differentiable_displacement
#check @kernel_continuousAt
#print axioms kernel_continuousAt
#check @kernel_differentiableAt
#print axioms kernel_differentiableAt

end StressTensor.IsingIII.WardCharge.Observable.Local.Slice
end
