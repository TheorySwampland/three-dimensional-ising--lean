module

public import UniqueCFT.Lattice.Inner.Far.Scale
public import UniqueCFT.Lattice.Inner.Far.Side
public import UniqueCFT.Lattice.Inner.Far.Bottom
public import UniqueCFT.Lattice.Inner.Far.ShellWindow
public import UniqueCFT.Entropy.Inner.Far.Charge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! All prices on a column and the complete two-wing comparison
refer to the same radius. The only angular error that does not
enter the finite-arm upper bound is the far straight charge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open MeasureTheory Set Real QFTModel.Ising3D
open UniqueCFT.Selection UniqueCFT.Selection.Loop UniqueCFT.Selection.WingMotion

theorem doubling (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ β ∈ Ioc (0:ℝ) (1/1000000), ∀ b ∈ Ioc 0 (β/4), ∀ x,
      (∫ s in Icc x (x+log 2), shellLog (planeEntropy ν) (armLength 8) β b s) ≤
        C * b^(1/4:ℝ) * supply ν b x +
          (2*b*(8/β))*(∫ s in Icc x (x+log 2), farLog ν (1/128) β s) := by
  obtain ⟨C,hC,hside⟩ := Column.exists_side_bound ν
  obtain ⟨D,hD,hbottom⟩ := Column.exists_bottom_bound ν
  refine ⟨80000*C + 4*D + 16,by positivity,?_⟩
  intro β hβ b hb x
  let g := Column.actual (exp x) β b
  have h : g.Valid := Column.actual_valid (exp_pos x) hβ hb
  have ha : b ∈ Ioc 0 1 := ⟨hb.1,h.b_small⟩
  obtain ⟨G,hi,hg,hc⟩ := hbottom g h
  obtain ⟨hj,hh⟩ := h.layer_charge (planeStripEntropy ν) (planeExteriorDecay ν)
    (planeEntropy_horizontalFlip ν) (hside g h (Column.actual_floor _ _ _)) hi hg hc
  exact (shell_window ν hβ hb x _ hj hh).trans (add_le_add_left
    (h.collect hC.le hD.le (supply_one ν ha x) (h.supply_small ν x rfl)
      (supply_terminal ν ha x)) _)

end UniqueCFT.Entropy.Sweep.Inner.Far
end
