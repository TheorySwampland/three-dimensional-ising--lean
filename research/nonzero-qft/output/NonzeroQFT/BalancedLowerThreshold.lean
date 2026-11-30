module

public import NonzeroQFT.BalancedLowerSimon
public import Mathlib.Topology.Order.Monotone

/-! A finite-volume plus-boundary contraction gives the critical Simon lower
bound at the infimum of the positive-magnetization temperatures. -/

@[expose] public section

noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter Set
open scoped Topology

/-- The finite-box Simon mass is continuous in the coupling, including when
the edge factor itself depends continuously on the coupling. -/
theorem continuous_simonBoxMass {edgeFactor : ℝ → ℝ} (he : Continuous edgeFactor) (n : ℕ) :
    Continuous (fun β => simonBoxMass (edgeFactor β) β n) := by
  have hw (σ : BoxConfig n) : Continuous (fun β => weight β .free σ) := by
    unfold weight
    fun_prop
  unfold simonBoxMass boxExpectation
  refine he.mul (continuous_finsetSum _ fun x _ => continuous_const.mul ?_)
  exact (continuous_finsetSum _ fun σ _ => continuous_const.mul (hw σ)).div
    (continuous_finsetSum _ fun σ _ => hw σ) (fun β => (freeBoxWeight_sum_pos β n).ne')

/-- A finite-volume upper bound by the unshifted plus magnetization times
the Simon mass gives the critical lower bound on that mass. -/
theorem one_le_simonBoxMass_critical_of_plus_contraction {edgeFactor : ℝ → ℝ}
    (he : Continuous edgeFactor)
    (hphase : ∃ β : ℝ, 0 ≤ β ∧ ∃ m > (0 : ℝ),
      Tendsto (fun r => boxExpectation r β .plus (fun σ => localSpin .plus σ 0)) atTop (𝓝 m))
    (n : ℕ)
    (hcontract : ∀ (β : ℝ), 0 ≤ β → ∀ᶠ r : ℕ in atTop,
      boxExpectation (r + (n + 1)) β .plus (fun σ => localSpin .plus σ 0) ≤
        simonBoxMass (edgeFactor β) β n *
          boxExpectation r β .plus (fun σ => localSpin .plus σ 0)) :
    1 ≤ simonBoxMass (edgeFactor criticalBeta) criticalBeta n := by
  let S : Set ℝ := {β | 0 ≤ β ∧ ∃ m > (0 : ℝ),
    Tendsto (fun r => boxExpectation r β .plus (fun σ => localSpin .plus σ 0)) atTop (𝓝 m)}
  have hS : S.Nonempty := hphase
  have hb : BddBelow S := ⟨0, fun _ hβ => hβ.1⟩
  have hclosed : IsClosed {β | 1 ≤ simonBoxMass (edgeFactor β) β n} :=
    isClosed_le continuous_const (continuous_simonBoxMass he n)
  apply closure_minimal _ hclosed (csInf_mem_closure hS hb)
  intro β hβ
  obtain ⟨hβ, m, hm, hlim⟩ := hβ
  have hle := le_of_tendsto_of_tendsto (hlim.comp (tendsto_add_atTop_nat (n + 1)))
    (tendsto_const_nhds.mul hlim) (hcontract β hβ)
  apply le_of_mul_le_mul_right _ hm
  simpa only [one_mul] using hle

end ConstructiveQFT.Model.Ising3D.ScalingLimit
