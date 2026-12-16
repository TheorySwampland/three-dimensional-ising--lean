module

public import UniqueCFT.Entropy.Inner.Rectangle.Region
public import UniqueCFT.Entropy.Strip.Ceiling
public import UniqueCFT.Lattice.PlaneEntropy
import Mathlib.Tactic.Linarith

/-! A uniform bound for all small panels by a single enclosing strip.
Only the one-site entropy bound is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle

open MeasureTheory Set

open QFTModel.Ising3D

theorem small (ν : CriticalState) (d : ℝ) (_hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, 0 < s → s ≤ d →
      wingGap (planeEntropy ν) (panel s false) (panel s true) ≤ C := by
  let U := strip (1000*d) (-(5000*d)) (5000*d)
  have hu : Window U := window_strip _ _ _
  have hb : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨2 * (volume.real U * Real.log 2),
    mul_nonneg (by norm_num) (mul_nonneg measureReal_nonneg hb), ?_⟩
  intro s hs hd
  have h (b : Bool) : average (planeEntropy ν) (panel s b) ≤ volume.real U * Real.log 2 := by
    have hw : Window (panel s b) := by cases b <;> exact window_strip _ _ _
    have hin : panel s b ⊆ U := by
      intro z hz
      cases b <;> simp only [U, panel, Bool.false_eq_true, ite_false, ite_true, mem_strip] at hz ⊢ <;>
        grind
    exact (average_le_area (planeEntropy_siteBound ν) (planeEntropy_empty ν) hw).trans
      (mul_le_mul_of_nonneg_right (measureReal_mono hin hu.bounded.measure_lt_top.ne) hb)
  unfold wingGap
  linarith only [h false,h true,average_nonneg (planeEntropy_nonneg ν) (panel s false ∩ panel s true),
    average_nonneg (planeEntropy_nonneg ν) (panel s false ∪ panel s true)]

end UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle
end
