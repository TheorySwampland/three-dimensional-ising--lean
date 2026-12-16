module

public import UniqueCFT.Geometry.Kelvin.Guard
public import UniqueCFT.Entropy.Contact.Region
import Mathlib.Tactic.Linarith

/-! A guarded piece lies in the true straight arm on its own side.
Only the vertical clearance and the disk exclusion are used, so
the additional protecting strip is allowed as well. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Kelvin

open Entropy.Sweep Metric

theorem guard_arm {r : ℝ} {z : ℂ} (hr : 0 < r) (hx : |z.re| ≤ 2*r)
    (hy : -2*r < z.im) (hy' : z.im < 0) (hn : r < ‖z+(r:ℂ)*Complex.I‖) :
    (z.re < 0 → z+(r:ℂ)*Complex.I ∈ leftArm r (3*r)) ∧
      (0 < z.re → z+(r:ℂ)*Complex.I ∈ rightArm r (3*r)) := by
  have hd : z+(r:ℂ)*Complex.I ∉ closedBall 0 r :=
    fun h => hn.not_ge (by simpa only [dist_zero_right] using mem_closedBall.mp h)
  have hu : |(z+(r:ℂ)*Complex.I).im| < r := by
    rw [Complex.add_im,Complex.mul_I_im,Complex.ofReal_re,abs_lt]
    constructor <;> linarith only [hy,hy']
  have he : (z+(r:ℂ)*Complex.I).re = z.re := by
    rw [Complex.add_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero]
  constructor
  · intro hz
    refine ⟨strip_subset_tube _ _ _ ⟨hu,?_,he.trans_lt hz⟩,hd⟩
    rw [he]
    linarith only [(abs_le.mp hx).1,hr]
  intro hz
  refine ⟨strip_subset_tube _ _ _ ⟨hu,hz.trans_eq he.symm,?_⟩,hd⟩
  rw [he]
  linarith only [(abs_le.mp hx).2,hr]

end UniqueCFT.Geometry.Kelvin
end
