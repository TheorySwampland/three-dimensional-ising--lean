module

public import StressTensor.IsingIII.DoubleCone.Delay.Segment
public import StressTensor.IsingIII.DoubleCone.Boundary.Frame.Main
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Smoothness in the real integration coordinates and both path
parameters. The homotopy derivative vanishes at height zero. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Delay

open Matrix Filter Set QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open UniqueCFT.Diamond (time)
open UniqueCFT.Diamond.Domain (vertical vertical_im)
open StressTensor.IsingIII.RealTime
open StressTensor.IsingIII.RealTime.Tube
open ComplexChart
open scoped Topology ContDiff

variable {n : ℕ} {K : Set (Point 2)} {c : Fin n → ℝ}

open Boundary (Param Regular box)
variable {X : Config 2 n} {S : Set (Config 2 n)} {b : ℝ}

abbrev Input (n : ℕ) := ℝ × Config 2 n

def stage (p : Param n) : Input n := (p.1 * p.2.1, p.2.2)
def drift (c : Fin n → ℝ) (y : Input n) : ComplexConfig 2 n :=
  fun i => gC (shifted (y.2 i) (y.1 * c i)) - Kernel.delay (y.1 * c i)

theorem sweep_eq (c : Fin n → ℝ) :
    sweep c = fun p => drift c (stage p) + fun i => Kernel.delay (p.1 * c i) := by
  funext p i
  simp only [sweep, drift, stage, Pi.add_apply, mul_sub, mul_one, sub_mul, Kernel.delay_sub]
  abel

theorem smooth_delay : ContDiff ℝ ∞ Kernel.delay := by
  exact (Complex.ofRealCLM.contDiff.mul (contDiff_const (c := Complex.I))).smul
    (contDiff_const (c := realPoint time))

theorem smooth_stage : ContDiff ℝ ∞ (stage (n := n)) := by
  unfold stage
  fun_prop

theorem smooth_vertical (c : Fin n → ℝ) :
    ContDiff ℝ ∞ (fun y : Input n => verticalPoints c y.1 y.2) := by
  refine contDiff_pi.mpr fun i => ?_
  exact (show ContDiff ℝ ∞ (fun y : Input n => realPoint (y.2 i)) by
    apply contDiff_pi.mpr
    intro j
    exact Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞
      (fun y : Input n => y.2 i j))).add (smooth_delay.comp (g := Kernel.delay)
        (f := fun y : Input n => y.1 * c i) (by fun_prop))

theorem smooth_drift (c : Fin n → ℝ) {y : Input n} (hx : ∀ i, y.2 i ∈ cone) :
    ContDiffAt ℝ ∞ (drift c) y := by
  refine contDiffAt_pi.mpr fun i => ?_
  have hd := (contDiffAt_gC (shifted_ne (hx i) (y.1 * c i))).restrict_scalars ℝ
  have he := contDiffAt_pi.mp ((smooth_vertical c).contDiffAt (x := y)) i
  exact (hd.comp y (f := fun p => verticalPoints c p.1 p.2 i) he).sub
    (smooth_delay.contDiffAt.comp y (f := fun p => p.1 * c i) (by fun_prop))

theorem smooth_sweep (c : Fin n → ℝ) {p : Param n} (hx : ∀ i, p.2.2 i ∈ cone) :
    ContDiffAt ℝ ∞ (sweep c) p := by
  rw [sweep_eq]
  refine ((smooth_drift c (y := stage p) hx).comp p
    (f := stage) smooth_stage.contDiffAt).add ?_
  refine contDiffAt_pi.mpr fun i => ?_
  exact smooth_delay.contDiffAt.comp p (f := fun q : Param n => q.1 * c i) (by fun_prop)

theorem regular_sweep (c : Fin n → ℝ) (hx : ∀ X ∈ S, ∀ i, X i ∈ cone) (b : ℝ) :
    Regular S b (sweep c) := fun p hp => smooth_sweep c (p := p) (hx _ hp.2.2)

/-- Changing the interpolation time produces an explicit factor of
height. The other parameter is kept fixed. -/
theorem stage_slide (p : Param n) : fderiv ℝ stage p Boundary.slide =
    p.1 • ((1, 0) : Input n) := by
  let l := fun s : ℝ => (p.1,s,p.2.2)
  have hl : HasDerivAt l Boundary.slide p.2.1 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have he : HasDerivAt (stage ∘ l) (p.1, (0 : Config 2 n)) p.2.1 := by
    simpa only [mul_one, stage, l, Function.comp_def] using
      (((hasDerivAt_id' p.2.1).const_mul p.1).prodMk (hasDerivAt_const p.2.1 p.2.2))
  have hp := (smooth_stage.differentiable (by simp) p).hasFDerivAt
  simpa only [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero] using
    (HasFDerivAt.comp_hasDerivAt (f := l) (l := stage) p.2.1 hp hl).unique he

theorem sweep_slide (c : Fin n → ℝ) {p : Param n} (hx : ∀ i, p.2.2 i ∈ cone) :
    fderiv ℝ (sweep c) p Boundary.slide =
      p.1 • fderiv ℝ (drift c) (stage p) (1, 0) := by
  let l := fun s : ℝ => (p.1,s,p.2.2)
  have hl : HasDerivAt l Boundary.slide p.2.1 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have hp := ((smooth_sweep c (p := p) hx).differentiableAt (by simp)).hasFDerivAt
  have hh := (smooth_drift c (y := stage p) hx).differentiableAt (by simp)
  have hg := (smooth_stage.differentiable (by simp) p).hasFDerivAt
  have hs := HasFDerivAt.comp_hasDerivAt (f := l) (l := stage) p.2.1 hg hl
  rw [stage_slide] at hs
  have hm := (HasFDerivAt.comp_hasDerivAt (f := stage ∘ l) (l := drift c)
    p.2.1 hh.hasFDerivAt hs).add_const (fun i => Kernel.delay (p.1 * c i))
  rw [map_smul] at hm
  have hv := HasFDerivAt.comp_hasDerivAt (f := l) (l := sweep c) p.2.1 hp hl
  rw [sweep_eq] at hv ⊢
  exact hv.unique hm

theorem lift_slide {c : Fin n → ℝ} (hx : ∀ X ∈ S, ∀ i, X i ∈ cone)
    (hi : ∀ p ∈ box S b, (Boundary.frame (sweep c) p).det ≠ 0) :
    Boundary.Lift (sweep c) S b Boundary.slide Prod.fst := by
  refine Boundary.lift_of_frame (V := fun p => fderiv ℝ (drift c) (stage p) (1,0))
    (regular_sweep c hx b) hi ?_ (fun p hp => sweep_slide c (p := p) (hx _ hp.2.2))
  intro p hp
  have hd := smooth_drift c (y := stage p) (hx _ hp.2.2)
  exact ((hd.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := ((1,0) : Input n)))).comp p (f := stage) smooth_stage.contDiffAt

#check @sweep_eq
#print axioms sweep_eq
#check @smooth_stage
#print axioms smooth_stage
#check @smooth_delay
#print axioms smooth_delay
#check @smooth_vertical
#print axioms smooth_vertical
#check @smooth_drift
#print axioms smooth_drift
#check @smooth_sweep
#print axioms smooth_sweep
#check @regular_sweep
#print axioms regular_sweep
#check @stage_slide
#print axioms stage_slide
#check @sweep_slide
#print axioms sweep_slide
#check @lift_slide
#print axioms lift_slide

end StressTensor.IsingIII.DoubleCone.Delay
end
