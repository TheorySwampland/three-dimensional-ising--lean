module

public import UniqueCFT.Lattice.Loop.ForceShift
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A lower bound at any point of the radius square. One unit of
the power-weighted cap is retained in each coordinate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Real Filter QFTModel.Ising3D Entropy.Sweep WingMotion FiniteArm

def capConstant (P : AngularProfile) := π / 2 * (radiusRatio P)⁻¹

theorem capConstant_pos (P : AngularProfile) : 0 < capConstant P :=
  mul_pos pi_div_two_pos (inv_pos.mpr (radiusRatio_pos P))

variable {ν : CriticalState} {P : AngularProfile} {c D K A X C ε x : ℝ}

theorem FarArmBound.radial (h : FarArmBound ν P.α (2*P.η) c D K A)
    (hc : 0 < c) (hc' : c ≤ 1) (hD : 0 ≤ D) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hr : Reserve P.p C P.η) (hp : P.p ≤ 1/12) (hC : freeCost K c + 2 ≤ C)
    (hX : ∀ u, pairReading ν P.α u ∈ Icc 0 X)
    (hε : ε ∈ Ioc 0 P.η) (hx : x ∈ Ioo P.a P.b) (t : ℝ) :
    π/2 * retainedGap ν P C ε (t+x) + capConstant P * P.p * capMean ν P.α P.p ε t -
      partialError ν P (radialError P X A) (1/32) ε t ≤
      π/2 * freeMean ν P.α P.p ε (t+x) := by
  have hη : 2 * P.η < π := by linarith only [hr.small,pi_gt_three]
  have hu := (h.average P.kernel hη hc hc' hD hK hA hr hp hε
    (mul_le_mul_of_nonneg_left hε.2 two_pos.le) (t+x) (hX _)).2
  have he := hε.1
  have hp₀ := hr.power
  have hs : P.p ≤ reserve P.p C ε - P.p - freeCost K c * (P.p + ε^(1/12:ℝ)) := by
    have hn : 0 ≤ ε^(1/12:ℝ) := by positivity
    unfold reserve
    linarith only [mul_le_mul_of_nonneg_right hC (add_nonneg hp₀.le hn),hn]
  have hv := (mul_le_mul_of_nonneg_left (capMean_shift ν P he hx t) hp₀.le).trans
    (mul_le_mul_of_nonneg_right hs (capMean_nonneg ν P.kernel P.p he (t+x)))
  have hX₀ := (hX 0).1.trans (hX 0).2
  have hw := mul_le_mul_of_nonneg_left (armReading_shift ν P hx t)
    (by positivity : 0 ≤ (X+512*A) * ε^(1/32:ℝ))
  unfold retainedGap partialError radialError capConstant
  linarith only [mul_le_mul_of_nonneg_left hu pi_div_two_pos.le,
    mul_le_mul_of_nonneg_left hv pi_div_two_pos.le,mul_le_mul_of_nonneg_left hw pi_div_two_pos.le]

end UniqueCFT.Selection.Loop
end
