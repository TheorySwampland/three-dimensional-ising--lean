module

public import UniqueCFT.Entropy.Loop.ForceParallel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! The height with the lower horizontal ray fixed. The moving arc
runs from the left plateau to the join. Clamping its angular coordinate
extends both velocities continuously across the two junctions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set Real MeasureTheory

def height (s u β x : ℝ) := -level s u β (x+(s+u)*sin β) + depth s u β

def shape (s u β : ℝ) := {z : ℂ | z.im < height s u β z.re}

def coord (s u β x : ℝ) := x + (s+u)*sin β

def phase (s u β x : ℝ) := arcsin (max 0 (min (coord s u β x/s) (sin β)))

def velS (s u β x : ℝ) :=
  (1 - cos (β - phase s u β x)) / cos (phase s u β x)

def velB (s u β x : ℝ) :=
  (s+u) * sin (β - phase s u β x) / cos (phase s u β x)

theorem height_zero (s u x : ℝ) : height s u 0 x = 0 := by
  simp only [height,level,depth,sin_zero,cos_zero,mul_zero,add_zero,sub_self]
  split_ifs <;> simp

theorem height_range {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (β x : ℝ) :
    height s u β x ∈ Icc 0 (depth s u β) :=
  ⟨by unfold height; linarith only [(level_range hs hu (x+(s+u)*sin β) β).2],
    add_le_of_nonpos_left (neg_nonpos.mpr (level_range hs hu _ _).1)⟩

section Measurable
variable {A : Type*} [MeasurableSpace A] {s u β x : A → ℝ}
    (hs : Measurable s) (hu : Measurable u) (hb : Measurable β) (hx : Measurable x)

include hs hu hb hx in
theorem measurable_height : Measurable (fun a => height (s a) (u a) (β a) (x a)) := by
  unfold height level drop depth
  apply Measurable.add _ (by fun_prop)
  apply Measurable.neg
  apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const
  apply Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop)
  exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

include hs hu hb in
theorem measurable_shape :
    MeasurableSet {p : A × ℂ | p.2 ∈ shape (s p.1) (u p.1) (β p.1)} :=
  measurableSet_lt (Complex.measurable_im.comp measurable_snd)
    (measurable_height (hs.comp measurable_fst) (hu.comp measurable_fst)
      (hb.comp measurable_fst) (Complex.measurable_re.comp measurable_snd))

include hs hu hb hx in
theorem measurable_phase : Measurable (fun a => phase (s a) (u a) (β a) (x a)) := by
  unfold phase coord
  apply continuous_arcsin.measurable.comp
  fun_prop

include hs hu hb hx in
theorem measurable_velS : Measurable (fun a => velS (s a) (u a) (β a) (x a)) := by
  have ht := measurable_phase hs hu hb hx
  exact (measurable_const.sub (measurable_cos.comp (hb.sub ht))).div (measurable_cos.comp ht)

include hs hu hb hx in
theorem measurable_velB : Measurable (fun a => velB (s a) (u a) (β a) (x a)) := by
  have ht := measurable_phase hs hu hb hx
  exact ((hs.add hu).mul (measurable_sin.comp (hb.sub ht))).div (measurable_cos.comp ht)

end Measurable

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
