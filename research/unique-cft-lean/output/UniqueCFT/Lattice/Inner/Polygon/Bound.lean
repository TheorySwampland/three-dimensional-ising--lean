module

public import UniqueCFT.Lattice.Inner.Polygon.Tip
public import UniqueCFT.Selection.Inner.Polygon.Width
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Feed a small-angle estimate into the same lattice moment appearing
on its right. The self-contribution is absorbed uniformly in time. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Loop QFTModel.Ising3D
open PolygonScale

/-- Scalar restrictions used to close the polygon feedback. -/
structure PolygonRange (α p γ A K ρ : ℝ) : Prop where
  time : 0 < α
  moment : 0 < γ
  short : γ < 1
  power : 0 ≤ p
  small : 8 * (A+2) * p ≤ γ/2
  growth : 0 ≤ A
  constant : 0 ≤ K
  fraction : 0 < ρ

/-- Fixed coefficient in the absorbed slope moment bound. -/
def momentFactor (Q p A : ℝ) := 1 + 4 * (2*Q) ^ ((A+2)*p)

/-- Fixed coefficient for the integrated short-arm bound. -/
def shortFactor (Q p γ A : ℝ) := momentFactor Q p A / (1-γ)

variable {ν : CriticalState} {α p γ A K ρ Q v : ℝ} {n₀ : ℕ}

namespace PolygonTip

theorem chosen (h : PolygonTip ν α p γ A K ρ n₀) (hr : PolygonRange α p γ A K ρ)
    (hq : PolygonScale K ρ n₀ Q) (hv : v ∈ Ioc (0:ℝ) 1) (t : ℝ) :
    residualMean ν α (tipWeight (width A Q v)) t v ≤
      1/2 * v ^ (4:ℝ) * (1 + polygonMoment ν α γ t + baseReading ν α p t) := by
  have hu := hq.order_large hv
  have hw := hq.width_small hv hr.growth
  have ht := h v hv _ hu.1 hu.2 _ ⟨hq.width_pos hv A, hw.2⟩ t
  exact ht.trans (mul_le_mul_of_nonneg_right (hq.tip_cost hr.constant hv A)
    (add_nonneg (add_nonneg zero_le_one (polygonMoment_nonneg ν hr.time hr.moment t))
      (baseReading_nonneg ν hr.time p t)))

theorem moment_bound (h : PolygonTip ν α p γ A K ρ n₀) (hr : PolygonRange α p γ A K ρ)
    (hq : PolygonScale K ρ n₀ Q) (t : ℝ) :
    polygonMoment ν α γ t ≤ momentFactor Q p A * (1 + baseReading ν α p t) := by
  let D := (2*Q) ^ ((A+2)*p)
  have hD : 0 ≤ D := rpow_nonneg (mul_pos two_pos hq.pos).le _
  have hs := baseReading_nonneg ν hr.time p t
  refine slopeMoment_absorb hr.moment hD (polygonMoment_integrable ν hr.time hr.moment t) ?_
  intro u hu
  have hw := hq.width_small hu hr.growth
  refine (straightDerivative_split ν hr.time hr.power (hq.width_pos hu A)
    hw.1 hu.1.le t).trans (add_le_add ?_ ?_)
  · refine (h.chosen hr hq hu t).trans ?_
    rw [div_eq_mul_one_div (1 + _ + _), mul_comm _ (1/2 : ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num)
      (rpow_le_one hu.1.le hu.2 (by norm_num)))
      (add_nonneg (add_nonneg zero_le_one (polygonMoment_nonneg ν hr.time hr.moment t)) hs)
  · exact (mul_le_mul_of_nonneg_right
      (hq.far_cost hu hr.growth hr.power hr.small) hs).trans_eq (mul_right_comm _ _ _)

theorem short_bound (h : PolygonTip ν α p γ A K ρ n₀) (hr : PolygonRange α p γ A K ρ)
    (hq : PolygonScale K ρ n₀ Q) (hv : v ∈ Ioc (0:ℝ) 1) (t : ℝ) :
    (∫ u in Ioc 0 v, straightDerivative ν α t u) ≤
      shortFactor Q p γ A * v ^ (1-γ) * (1 + baseReading ν α p t) := by
  have he := integral_le_moment hr.moment hr.short (straightDerivative_nonneg ν hr.time t)
    (residualMean_antitone ν hr.time unitTest t) (polygonMoment_integrable ν hr.time hr.moment t)
    hv (integrable_residualMean ν hr.time unitTest t v)
  refine he.trans ((mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (h.moment_bound hr hq t) (sub_nonneg.mpr hr.short.le))
    (rpow_nonneg hv.1.le _)).trans_eq ?_)
  unfold shortFactor
  ring

theorem mean (h : PolygonTip ν α p γ A K ρ n₀) (hr : PolygonRange α p γ A K ρ)
    (hq : PolygonScale K ρ n₀ Q) :
    PolygonMean ν α p γ (shortFactor Q p γ A) := by
  intro u hu t
  rw [armReading_eq ν hr.time hu.1.le, div_le_iff₀ hu.1]
  refine (h.short_bound hr hq hu t).trans_eq ?_
  rw [sub_eq_add_neg 1 γ, rpow_add hu.1, rpow_one]
  ring

end PolygonTip

end UniqueCFT.Selection.FiniteArm
end
