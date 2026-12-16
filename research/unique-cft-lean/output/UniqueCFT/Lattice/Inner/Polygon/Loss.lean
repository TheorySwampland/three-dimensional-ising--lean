module

public import UniqueCFT.Lattice.Inner.Polygon.Bound
public import UniqueCFT.Selection.Inner.Polygon.Split
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Separate the discarded unit-arm cost at relative length v and
angular aperture σ. The only geometric input is the tip charge at v. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Loop QFTModel.Ising3D
open PolygonScale

variable {ν : CriticalState} {α p γ A K ρ Q v σ C η ε : ℝ} {n₀ : ℕ}

theorem residualMean_tip_le (ν : CriticalState) (hα : 0 < α) (hv : 0 ≤ v) (t σ : ℝ) :
    residualMean ν α (tipWeight σ) t v ≤ straightDerivative ν α t v := by
  have h := residualMean_compare ν hα (tipTest σ) unitTest unitTest (d := 0)
    (fun θ hθ => by simpa using (tipTest σ |>.bounds θ hθ.1.le).2) hv t
  simpa only [zero_mul, add_zero, straightDerivative] using h

theorem unitLoss_split (ν : CriticalState) (hα : 0 < α) (hr : Reserve p C η)
    (he : ε ∈ Ioc 0 η) (hv : v ∈ Ioc (0:ℝ) 1) (hσ : 0 < σ) (t : ℝ) :
    smooth α (unitLoss ν (retainedMask p C ε)) t ≤
      (∫ u in Ioc 0 v, straightDerivative ν α t u) +
        residualMean ν α (tipWeight σ) t v +
        ε / σ * ∫ u in Ioc 0 1, straightDerivative ν α t u := by
  have hc := hr.bounds he
  have hc' := hc.2.trans (show (1:ℝ)/2 ≤ 1 by norm_num)
  have hw := retainedTest hr.power.le he.1 hc.1 hc'
  rw [retainedMask, loss_eq ν hα hw]
  exact integral_discarded hv (integrable_residualMean ν hα unitTest t 1)
    (integrable_residualMean ν hα (tipTest σ) t 1)
    (integrable_residualMean ν hα hw.complement t 1)
    (residualMean_antitone ν hα (tipTest σ) t)
    (residualMean_nonneg ν hα (tipTest σ) hv.1.le t)
    (fun _ hu => residualMean_tip_le ν hα hu.1.le t σ)
    (fun _ hu => residualMean_compare ν hα hw.complement (tipTest σ) unitTest
      (fun _ hθ => discarded_le_tip_add hr.power.le he.1 hc.1 hc' hσ hθ.1.le) hu.1.le t)

theorem momentFactor_pos (p A : ℝ) (hQ : 0 < Q) : 0 < momentFactor Q p A :=
  add_pos zero_lt_one (mul_pos (by norm_num) (rpow_pos_of_pos (mul_pos two_pos hQ) _))

theorem shortFactor_pos (p A : ℝ) (hQ : 0 < Q) (hγ : γ < 1) :
    0 < shortFactor Q p γ A := div_pos (momentFactor_pos _ _ hQ) (sub_pos.mpr hγ)

namespace PolygonTip

theorem tip_bound (h : PolygonTip ν α p γ A K ρ n₀) (hr : PolygonRange α p γ A K ρ)
    (hq : PolygonScale K ρ n₀ Q) (hv : v ∈ Ioc (0:ℝ) 1) (t : ℝ) :
    residualMean ν α (tipWeight (width A Q v)) t v ≤
      ((1 + momentFactor Q p A)/2) * v ^ (1-γ) * (1 + baseReading ν α p t) := by
  have ht := h.moment_bound hr hq t
  have hj := polygonMoment_nonneg ν hr.time hr.moment t
  have hs := baseReading_nonneg ν hr.time p t
  have hu := rpow_le_rpow_of_exponent_ge hv.1 hv.2
    (show 1-γ ≤ (4:ℝ) by linarith only [hr.moment])
  refine (h.chosen hr hq hv t).trans ?_
  have he : 1 + polygonMoment ν α γ t + baseReading ν α p t ≤
      (1 + momentFactor Q p A) * (1 + baseReading ν α p t) := by
    linarith only [ht]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 1/2))
    he (by linarith only [hj,hs]) (mul_nonneg (by norm_num) (rpow_nonneg hv.1.le _))).trans_eq ?_
  ring

theorem unit_bound (h : PolygonTip ν α p γ A K ρ n₀) (hr : PolygonRange α p γ A K ρ)
    (hq : PolygonScale K ρ n₀ Q) (t : ℝ) :
    (∫ u in Ioc 0 1, straightDerivative ν α t u) ≤
      shortFactor Q p γ A * (1 + baseReading ν α p t) := by
  simpa only [one_rpow, mul_one] using h.short_bound hr hq ⟨zero_lt_one,le_rfl⟩ t

end PolygonTip

end UniqueCFT.Selection.FiniteArm
end
