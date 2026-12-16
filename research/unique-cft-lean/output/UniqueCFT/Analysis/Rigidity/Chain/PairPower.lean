module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reserve a fixed part of the exponent gap before choosing any
bound on the allowed derivative. The neighbourhood may then shrink
when this bound increases. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open Filter Set
open scoped Topology

variable {t : ℝ}

theorem pair_power (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ β ∈ Ioo (0:ℝ) 1, ∃ η ∈ Ioo (0:ℝ) 1, ∀ A > (0:ℝ), ∀ᶠ r in 𝓝 (0:ℝ),
      0 ≤ r → ∀ z ≥ (0:ℝ), z^t ≤ A*r^(1-η) → z ≤ r^(1+β) := by
  let β := (1-t)/4
  have hb : β ∈ Ioo (0:ℝ) 1 := by
    unfold β
    constructor <;> linarith only [ht.1,ht.2]
  let s := 1-β-(1+β)*t
  have hs : 0 < s := by
    unfold s β
    linarith only [ht.2,sq_nonneg (1-t)]
  refine ⟨β,hb,β,hb,fun A hA => ?_⟩
  have hc : ContinuousAt (fun r : ℝ => A*r^s) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 s (.inr hs.le))
  have he : A*(0:ℝ)^s < 1 := by rw [Real.zero_rpow hs.ne',mul_zero]; exact zero_lt_one
  filter_upwards [hc.eventually (eventually_lt_nhds he)] with r hr hp z hz hu
  apply (Real.rpow_le_rpow_iff hz (Real.rpow_nonneg hp _) ht.1).mp
  rw [← Real.rpow_mul hp]
  rcases hp.eq_or_lt with h|h
  · rw [← h,Real.zero_rpow (by linarith only [hb.2] : 1-β ≠ 0),mul_zero] at hu
    exact hu.trans (Real.rpow_nonneg hp _)
  have hh : 1-β = s + (1+β)*t := (sub_add_cancel _ _).symm
  rw [hh,Real.rpow_add h,← mul_assoc] at hu
  exact hu.trans (mul_le_of_le_one_left (Real.rpow_nonneg hp _) hr.le)

end UniqueCFT.Rigidity.Chain
end
