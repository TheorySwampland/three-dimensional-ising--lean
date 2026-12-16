module

public import UniqueCFT.Lattice.Loop.Force
public import UniqueCFT.Lattice.Loop.Measured
public import UniqueCFT.Entropy.Loop.ForceAverage
public import UniqueCFT.Lattice.Loop.Band
import Mathlib.Tactic.Linarith

/-! A measurable extension of the sampled upper wing. Outside the
admissible angle and radius range, the work is identically zero.
The test law will always be supported on the physical sector. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open Entropy Entropy.Sweep UniqueCFT.Geometry Real Set MeasureTheory Filter QFTModel.Ising3D

def Comparable (z : ℝ × ℝ) : Prop :=
  exp z.2 ≤ 2 * exp z.1 ∧ exp z.1 ≤ 2 * exp z.2

def admissible (η β : ℝ) (z : ℝ × ℝ) : Prop := β ∈ Ioc 0 η ∧ Comparable z

def paddingTail : ArcTail where
  N := 1
  s := 1
  β := 1
  ray := 0
  gap := fun _ => 0
  N_pos := zero_lt_one
  s_pos := zero_lt_one
  β_pos := zero_lt_one
  β_lt := by linarith [pi_gt_three]
  ray_nonneg := le_rfl
  nonneg := fun _ _ => le_rfl
  sine := by simp
  weight := by simp

def paddingContact : UpperContact (fun _ _ _ => 0) where
  side := paddingTail
  R := 1
  small := by norm_num [paddingTail]
  large := by norm_num [paddingTail]
  e := fun _ => 0
  isolated := by simp
  nonneg := fun _ _ => le_rfl
  force := by simp [paddingTail,ArcTail.force]

variable (ν : CriticalState) {η : ℝ} (g : Shoulder.Balance (planeEntropy ν) η)

open scoped Classical

def fixedWing (β t : ℝ) (z : ℝ × ℝ) : SingleWing ℂ := by
  classical
  exact if h : admissible η β z then
    planeWing ν (Shoulder.upper (planeStripEntropy ν) g (planeExteriorDecay ν)
      (exp_pos t) (exp_pos z.2) (exp_pos z.1) h.1 h.2.1 h.2.2)
    else planeWing ν paddingContact

theorem fixedWing_placed {β : ℝ} {z : ℝ × ℝ} (h : admissible η β z) (t : ℝ) :
    (fixedWing ν g β t z).Placed (planeEntropy ν) (planeForce ν) β t z := by
  rw [fixedWing, dite_eq_left h]
  exact planeWing_placed ν _ rfl rfl rfl rfl

theorem fixedWing_physical {β : ℝ} {z : ℝ × ℝ} (h : admissible η β z) (t : ℝ) :
    Shoulder.Physical (fixedWing ν g β t z) (planeEntropy ν)
      (exp t) (exp z.1) (exp z.2) β := by
  rw [fixedWing, dite_eq_left h]
  exact Shoulder.physical (planeStripEntropy ν) (planeStripRate_bounded ν) g
    (planeExteriorDecay ν) (exp_pos t) (exp_pos z.2) (exp_pos z.1) h.1 h.2.1 h.2.2

theorem fixedWing_work (β t : ℝ) (z : ℝ × ℝ) :
    (fixedWing ν g β t z).work = if admissible η β z then
      Shoulder.payment (planeEntropy ν) (exp t * exp z.2) (exp t * exp z.1) β else 0 := by
  classical
  split
  · rename_i h
    exact (fixedWing_physical ν g h t).work
  · rename_i h
    rw [fixedWing, dite_eq_right h]
    change paddingTail.work / paddingTail.β = 0
    simp [paddingTail, ArcTail.work]

theorem fixedWing_measurable {X : Type*} [MeasurableSpace X] {β t : X → ℝ} {z : X → ℝ × ℝ}
    (hb : Measurable β) (ht : Measurable t) (hz : Measurable z) :
    Measurable (fun x => (fixedWing ν g (β x) (t x) (z x)).work) := by
  have hc : MeasurableSet {x | admissible η (β x) (z x)} :=
    (hb measurableSet_Ioc).inter
      ((measurableSet_le (measurable_exp.comp hz.snd)
        (measurable_const.mul (measurable_exp.comp hz.fst))).inter
      (measurableSet_le (measurable_exp.comp hz.fst)
        (measurable_const.mul (measurable_exp.comp hz.snd))))
  simp only [fixedWing_work]
  exact Measurable.ite hc (Shoulder.measurable_payment _
    ((measurable_exp.comp ht).mul (measurable_exp.comp hz.snd))
    ((measurable_exp.comp ht).mul (measurable_exp.comp hz.fst)) hb) measurable_const

theorem fixedWing_band (ε : ℝ) : Measurable (bandSample ε (fixedWing ν g)) :=
  Measurable.ite (measurableSet_le measurable_const measurable_fst)
    (fixedWing_measurable ν g (measurable_const.mul measurable_fst)
      measurable_snd.snd measurable_snd.fst) measurable_const

theorem fixedWing_raw (μ : Measure (ℝ × ℝ)) [SFinite μ] (β : ℝ) :
    Measurable (rawWork μ (fixedWing ν g β)) := by
  have hm : Measurable (fun p : ℝ × (ℝ × ℝ) => (fixedWing ν g β p.1 p.2).work) :=
    fixedWing_measurable ν g measurable_const measurable_fst measurable_snd
  exact hm.stronglyMeasurable.integral_prod_right.measurable

end UniqueCFT.Selection.Loop
end
