module

public import UniqueCFT.Entropy.Repair.Join.Link
import Mathlib.Tactic.Linarith

/-! The label law is restricted to comparable physical radii.
The active coordinate is the cap radius on a positive side and
the inner radius on a negative side. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Join

open Geometry Sweep Anchor Set MeasureTheory

def range : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc (1/2:ℝ) 6 ∧ z.2 ∈ Icc (z.1/3) (2*z.1/3)}

theorem measurable_range : MeasurableSet range :=
  (measurable_fst measurableSet_Icc).inter
    ((measurableSet_le (measurable_fst.div_const _) measurable_snd).inter
      (measurableSet_le measurable_snd ((measurable_const.mul measurable_fst).div_const _)))

theorem contained {z : ℝ × ℝ} (hz : z ∈ range) :
    z ∈ Icc (1/2:ℝ) 6 ×ˢ Icc (0:ℝ) 6 :=
  ⟨hz.1,by linarith only [hz.1.1,hz.2.1],by linarith only [hz.1.2,hz.2.2]⟩

instance range_finite : IsFiniteMeasure (volume.restrict range) :=
  isFiniteMeasure_restrict.mpr ((measure_mono (show range ⊆ Icc (1/2:ℝ) 6 ×ˢ Icc (0:ℝ) 6 from
    fun _ h => contained h)).trans_lt ((isCompact_Icc.prod isCompact_Icc).measure_lt_top)).ne

namespace Link

variable (j : Link) {s y : ℝ}

theorem inside (hz : (s,y) ∈ range) :
    y ∈ Ioo (j.total s/8) (7*j.total s/8) := by
  have hh : s ∈ Icc (1/2:ℝ) 6 ∧ y ∈ Icc (s/3) (2*s/3) := hz
  unfold total
  cases j.role <;> constructor <;> linarith only [hh.1.1,hh.2.1,hh.2.2]

theorem physical (hz : (s,y) ∈ range) :
    let z := j.chart s y
    0 < z.1 ∧ 0 < z.2 ∧ z.2 ≤ 2*z.1 ∧ z.1 ≤ 2*z.2 ∧ z.1+z.2 = s ∧ |j.signed z.1 z.2| = y := by
  have hh : s ∈ Icc (1/2:ℝ) 6 ∧ y ∈ Icc (s/3) (2*s/3) := hz
  have hy : 0 < y := by linarith only [hh.1.1,hh.2.1]
  have hs : 0 < s-y := by linarith only [hh.1.1,hh.2.2]
  unfold chart signed
  cases j.role <;> simp only [abs_neg,abs_of_pos hy,hy,hs,true_and,and_true,sub_add_cancel,
    add_sub_cancel, and_self, and_true] <;> constructor <;> linarith only [hh.2.1,hh.2.2]

theorem normalized_mem {R r : ℝ} (hs : R+r ∈ Icc (1/2:ℝ) 6)
    (h₁ : r ≤ 2*R) (h₂ : R ≤ 2*r) : j.normalized (R+r,r) ∈ range := by
  unfold normalized
  cases j.role <;> exact ⟨hs,by dsimp; linarith only [h₁,h₂],by dsimp; linarith only [h₁,h₂]⟩

end Link
end UniqueCFT.Entropy.Repair.Join
end
