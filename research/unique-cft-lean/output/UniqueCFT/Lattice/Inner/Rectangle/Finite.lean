module

public import UniqueCFT.Lattice.Inner.Rectangle.Limit
public import UniqueCFT.Lattice.Inner.Rectangle.Small
public import UniqueCFT.Entropy.Inner.Rectangle.Shrink
public import UniqueCFT.Entropy.Inner.Polygon.LongWing
public import UniqueCFT.Lattice.PlaneRectangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform finite-wing comparison in the actual critical lattice law.
The large-radius estimate comes from the two guarded disk contacts,
and the small-radius estimate from a bounded set of possible sites. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open QFTModel.Ising3D Set

theorem finite_rectangle (ν : CriticalState) :
    ∃ C : ℝ, 0 ≤ C ∧ FiniteRectangle (planeEntropy ν) C := by
  obtain ⟨C,d,hC,hd,h⟩ := exists_planeRectangleDomination ν
  obtain ⟨K,hK,hsmall⟩ := Rectangle.small ν d hd
  let A := K + 14*(C*10003) + 2
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨A,ha,?_⟩
  intro q hq l hl a h₁ b h₂
  let s := q / 1000
  have hs : 0 < s := by unfold s; positivity
  have he : 1000*s = q := by unfold s; ring
  have hr : q/100 = 10*s := by unfold s; ring
  have hh := planeEntropy_submodular ν
  have ht := planeEntropy_translation ν
  have hv := excess_nonneg hh ht (planeEntropy_nonneg ν) (10*s)
    (show 0 ≤ 1000*(10*s) by positivity)
  have hm := Rectangle.shrink hh ht hs (l := l) (a := a) (b := b)
    (by rwa [he]) (by rwa [he]) (by rwa [he])
  rw [he] at hm
  refine hm.trans ?_
  rw [hr,mul_add,mul_one]
  rcases le_total s d with hs'|hs'
  · exact (hsmall s hs hs').trans ((show K ≤ A by unfold A; linarith only [hC]).trans
      (le_add_of_nonneg_right (mul_nonneg ha hv)))
  · exact (Rectangle.large ν h hC.le hs hs').trans (add_le_add
      (by unfold A; linarith only [hK])
      (mul_le_mul_of_nonneg_right (by unfold A; linarith only [hC,hK]) hv))

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
