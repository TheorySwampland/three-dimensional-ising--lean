module

public import UniqueCFT.Entropy.Loop.Corner.PivotCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A quarter turn identifies the boundary measurement at a given
angle with a fixed, untruncated graph. In particular the observed
difference of pressures no longer depends on the pivot separation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner.Pivot

open Set MeasureTheory Real TwoSided

def mark (s β x : ℝ) := Complex.mk (-profile s β (-x)) x

def gap (S : Finset Site → ℝ) (s x β : ℝ) :=
  inside S (graph s β) (mark s β x) - pressure S (graph s β) (mark s β x)

def quarter := Circle.exp (-(π/2))

def shift (s T β : ℝ) := Complex.mk 0 (tan (β/2)*T - s/cos (β/2))

theorem move (s T β : ℝ) (z : ℂ) :
    rotation quarter z + shift s T β =
      Complex.mk z.im (-z.re + (tan (β/2)*T - s/cos (β/2))) := by
  rw [rotation_apply,quarter,Circle.coe_exp]
  apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,cos_neg,sin_neg,cos_pi_div_two,
    sin_pi_div_two,shift] <;> ring

theorem move_graph (s T β : ℝ) (z : ℂ) :
    rotation quarter z + shift s T β ∈ below s T β ↔ z ∈ graph s β := by
  rw [move]
  change -z.re + (tan (β/2)*T-s/cos (β/2)) < pivotHeight s T β z.im ↔
    -profile s β (-z.im) < z.re
  rw [pivotHeight,profile_even]
  constructor <;> intro h <;> linarith only [h]

theorem move_mark (s T β x : ℝ) :
    rotation quarter (mark s β x) + shift s T β = Complex.mk x (pivotHeight s T β x) := by
  rw [move]
  unfold mark pivotHeight
  congr 1
  dsimp only
  rw [profile_even]
  ring

theorem defect_graph (S : Finset Site → ℝ) (s T β x : ℝ) :
    defect S s T β (Complex.mk x (pivotHeight s T β x)) = gap S s x β := by
  rw [defect,←move_mark,inside_motion S quarter (shift s T β) (move_graph s T β),
    pressure_motion S quarter (shift s T β) (move_graph s T β)]
  rfl

theorem measurable_gap (S : Finset Site → ℝ) (s : ℝ) :
    Measurable (Function.uncurry (gap S s)) := by
  have hm : Measurable (fun p : ℝ × ℝ => Complex.mk p.1 (pivotHeight s 0 p.2 p.1)) :=
    Complex.measurableEquivRealProd.symm.measurable.comp (measurable_fst.prodMk
      ((measurable_pivotHeight₂ s 0).comp measurable_swap))
  change Measurable (fun p : ℝ × ℝ => gap S s p.1 p.2)
  simpa only [defect_graph] using
    measurable_defect S s 0 measurable_snd hm

variable {S : Finset Site → ℝ} {M : ℝ}

theorem gap_nonneg (h : StripEntropy S M) (he : ExteriorDecay S) (s x β : ℝ) :
    0 ≤ gap S s x β :=
  sub_nonneg.mpr (pressure_le_inside h.submod h.site he (measurable_graph s β) _)

theorem gap_bound (hm : SiteBound S M) (s x β : ℝ) :
    |gap S s x β| ≤ 2*M := by
  rw [gap,two_mul]
  exact (abs_sub _ _).trans (add_le_add (inside_bound hm _ _) (pressure_bound hm _ _))

end UniqueCFT.Entropy.Sweep.Shoulder.Corner.Pivot
end
