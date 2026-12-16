module

public import UniqueCFT.Entropy.Loop.Corner.PivotHeight
public import UniqueCFT.Entropy.Loop.TorqueBracket
import Mathlib.Tactic.Linarith

/-! Measure the gap between the one-sided and two-sided pressures
on the graph at the angle of entry. The angle is selected only on
the swept set, with zero elsewhere. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner.Pivot

open Real Set MeasureTheory TwoSided

def swept (s T : ℝ) := added T (pivotHeight s T 0) (pivotHeight s T (π/2))

open Classical in
def time (s T : ℝ) (z : ℂ) :=
  if z ∈ swept s T then sSup {b ∈ Icc (0:ℝ) (π/2) | pivotHeight s T b z.re = z.im} else 0

def below (s T β : ℝ) := {z : ℂ | z.im < pivotHeight s T β z.re}

def defect (S : Finset Site → ℝ) (s T β : ℝ) (z : ℂ) :=
  inside S (below s T β) z - pressure S (below s T β) z

def cost (S : Finset Site → ℝ) (s T : ℝ) (z : ℂ) :=
  defect S s T (time s T z) z

variable {S : Finset Site → ℝ} {M : ℝ}

theorem measurable_below (s T β : ℝ) : MeasurableSet (below s T β) :=
  measurableSet_lt Complex.measurable_im ((measurable_pivotHeight s T β).comp Complex.measurable_re)

theorem measurable_defect {X : Type*} [MeasurableSpace X] (S : Finset Site → ℝ) (s T : ℝ)
    {b : X → ℝ} {f : X → ℂ} (hb : Measurable b) (hf : Measurable f) :
    Measurable (fun p => defect S s T (b p) (f p)) := by
  have hm : MeasurableSet {p : X × ℂ | p.2 ∈ below s T (b p.1)} :=
    measurableSet_lt (Complex.measurable_im.comp measurable_snd)
      ((measurable_pivotHeight₂ s T).comp ((hb.comp measurable_fst).prodMk
        (Complex.measurable_re.comp measurable_snd)))
  exact (measurable_inside S (K := fun x => below s T (b x)) hm hf).sub
    (measurable_pressure S (K := fun x => below s T (b x)) hm hf)

theorem defect_nonneg (h : StripEntropy S M) (he : ExteriorDecay S) (s T β : ℝ) (z : ℂ) :
    0 ≤ defect S s T β z :=
  sub_nonneg.mpr (pressure_le_inside h.submod h.site he (measurable_below _ _ _) _)

theorem cost_nonneg (h : StripEntropy S M) (he : ExteriorDecay S) (s T : ℝ) (z : ℂ) :
    0 ≤ cost S s T z :=
  defect_nonneg h he _ _ _ _

theorem cost_bound (hm : SiteBound S M) (s T : ℝ) (z : ℂ) :
    |cost S s T z| ≤ 2*M := by
  rw [cost,defect,two_mul]
  exact (abs_sub _ _).trans (add_le_add (inside_bound hm _ _) (pressure_bound hm _ _))

end UniqueCFT.Entropy.Sweep.Shoulder.Corner.Pivot
end
