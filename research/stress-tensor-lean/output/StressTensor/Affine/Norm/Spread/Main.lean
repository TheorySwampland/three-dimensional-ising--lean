module

public import StressTensor.Affine.Norm.Spread.Measure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform three-dimensional upper mass bound on every positive
radius, also strictly below the mesh. The construction is valid for
arbitrary finite domains and vanishing detector weights. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Spread

open MeasureTheory QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Overlap (varianceScale)

private theorem half_cube {r d Q : ℝ} (hr : 0 < r) (hQ : 4096*d ≤ Q^2) :
    64*d * (2 * (2*r))^3 ≤ (Q*r^(3/2 : ℝ))^2 := by
  rw [mul_pow Q, ← Real.rpow_mul_natCast hr.le,
    show (3/2:ℝ) * ↑(2:ℕ) = ↑(3:ℕ) by norm_num, Real.rpow_natCast]
  convert mul_le_mul_of_nonneg_right hQ (pow_nonneg hr.le 3) using 1
  ring

theorem exists_data (ν : CriticalState) {dmax : ℝ} (hd : 0 < dmax) :
    ∃ Q : ℝ, 1 ≤ Q ∧ ∀ (D : Finset Site) (b : Site → ℝ) (s : ℕ) (o : Site) (l : ℝ),
      0 < l → 1 ≤ l*s → (∀ i, b i ^ 2 ≤ dmax / varianceScale ν s) →
      Nonempty (Data ν D b s o l Q) := by
  let Q := max 1 (Real.sqrt (4096*dmax))
  have hQ : 4096*dmax ≤ Q^2 :=
    (Real.sq_sqrt (by positivity)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) _)
  refine ⟨Q, le_max_left _ _, fun D b s o l hl hls hb => ?_⟩
  have hs : 0 < s := Nat.pos_of_ne_zero fun h => by norm_num [h] at hls
  have hu := scatter_le ν D b s o l hd hs hb MeasurableSet.univ
    (show 0 < 2*l by positivity) (c := center s o) (fun x _ => support hs hls x)
  refine ⟨⟨scatter ν D b s o l, ⟨hu.trans_lt ENNReal.ofReal_lt_top⟩,
    mass ν D b s o l hs, ?_, ?_, ?_, ?_, precise hs⟩⟩
  · intro x r hr
    have he := scatter_le ν D b s o l hd hs hb Metric.isClosed_closedBall.measurableSet
      (show 0 < 2*r by positivity) (c := x.val) (T := Metric.closedBall x r)
      (fun z hz _ => Metric.mem_closedBall.mpr
        ((Metric.mem_closedBall.mp hz).trans (by linarith only [hr])))
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
    exact half_cube hr hQ
  · refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
    exact half_cube hl hQ
  · intro x y
    linarith only [(distance hs x y).1]
  · intro x y
    linarith only [(distance hs x y).2]

end StressTensor.Affine.Spread
end
