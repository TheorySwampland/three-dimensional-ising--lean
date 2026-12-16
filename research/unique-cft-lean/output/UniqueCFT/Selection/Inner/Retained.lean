module

public import UniqueCFT.Selection.Inner.Cut
public import UniqueCFT.Entropy.Inner.Angle

/-! Application of the angular mask estimates to the transport weights. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

variable {p ε c : ℝ}

/-- The ε charge remains valid for the full transport-reserved mask.
In particular the coefficient c need not tend to zero. -/
theorem retainedCut_valid (hp : 0 ≤ p) (hε : 0 < ε) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    Mask (angleMask (retainedCut p ε c)) ε := by
  refine angleMask_valid (measurable_retainedCut _ _ _)
    (fun _ hθ => retainedCut_bounds hp hε hθ hc hc') ?_
  intro t ht
  rcases le_total t ε with h | h
  · exact (mul_le_of_le_one_right ht (sub_le_self _
      (retainedCut_bounds hp hε ht hc hc').1)).trans h
  rw [retainedCut_large hp hε h, sub_sub_cancel,
    mul_left_comm, mul_div_cancel₀ _ (hε.trans_le h).ne']
  exact mul_le_of_le_one_left hε.le hc'

theorem powerCut_valid (hp : 0 ≤ p) (hε : 0 < ε) :
    Mask (angleMask (powerCut p ε)) ε := by
  have he : retainedCut p ε 0 = powerCut p ε := by
    funext θ
    simp only [retainedCut, zero_mul, sub_zero]
  rw [← he]
  exact retainedCut_valid hp hε le_rfl zero_le_one

end UniqueCFT.Entropy.Sweep.Inner
end
