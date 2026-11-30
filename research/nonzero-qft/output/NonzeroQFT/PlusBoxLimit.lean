module

public import NonzeroQFT.PlusBoxLimitRestriction
public import NonzeroQFT.PlusBoxLimitPositive
public import Mathlib.Topology.Order.MonotoneConvergence

/-! The limit of the pinned plus-box magnetization and its relation to the
definition of the critical coupling in the lattice problem. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter Set
open scoped Topology

/-- Infinite-volume plus magnetization at the origin as the infimum of the
finite-box values. For nonnegative coupling box comparison makes these decrease. -/
def plusMagnetizationLimit (β : ℝ) : ℝ :=
  ⨅ r : ℕ, boxExpectation r β .plus (fun σ => localSpin .plus σ 0)

theorem boxExpectation_plus_origin_nonneg {β : ℝ} (hβ : 0 ≤ β) (r : ℕ) :
    0 ≤ boxExpectation r β .plus (fun σ => localSpin .plus σ 0) :=
  boxExpectation_plus_spin_nonneg r hβ 0 (by simp [box, Fintype.mem_piFinset])

theorem plusMagnetizationLimit_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ plusMagnetizationLimit β :=
  le_ciInf (boxExpectation_plus_origin_nonneg hβ)

theorem plusMagnetizationLimit_le_boxExpectation {β : ℝ} (hβ : 0 ≤ β) (r : ℕ) :
    plusMagnetizationLimit β ≤ boxExpectation r β .plus (fun σ => localSpin .plus σ 0) :=
  ciInf_le ⟨0, forall_mem_range.mpr (boxExpectation_plus_origin_nonneg hβ)⟩ r

theorem plusMagnetizationLimit_mem_Icc {β : ℝ} (hβ : 0 ≤ β) :
    plusMagnetizationLimit β ∈ Icc 0 1 :=
  ⟨plusMagnetizationLimit_nonneg hβ, (plusMagnetizationLimit_le_boxExpectation hβ 0).trans
    ((le_abs_self _).trans (boxExpectation_localSpin_abs_le_one 0 β .plus 0))⟩

/-- In particular the full sequence of boxes converges, for every nonnegative
coupling, with the same finite-volume convention as in `criticalBeta`. -/
theorem tendsto_boxExpectation_plus_origin {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun r => boxExpectation r β .plus (fun σ => localSpin .plus σ 0))
      atTop (𝓝 (plusMagnetizationLimit β)) := by
  apply tendsto_atTop_ciInf (boxExpectation_plus_origin_antitone hβ)
  exact ⟨0, forall_mem_range.mpr (boxExpectation_plus_origin_nonneg hβ)⟩

/-- The pinned critical coupling can equivalently be written using the canonical
limit of all plus boxes, with no subsequence choice. -/
theorem criticalBeta_eq_sInf_plusMagnetizationLimit :
    criticalBeta = sInf {β : ℝ | 0 ≤ β ∧ 0 < plusMagnetizationLimit β} := by
  unfold criticalBeta
  congr 1
  ext β
  constructor
  · rintro ⟨hβ, m, hm, hlim⟩
    exact ⟨hβ, (tendsto_nhds_unique hlim (tendsto_boxExpectation_plus_origin hβ)) ▸ hm⟩
  · rintro ⟨hβ, hm⟩
    exact ⟨hβ, _, hm, tendsto_boxExpectation_plus_origin hβ⟩

/-- A positive limiting plus magnetization places its coupling at or above
the pinned threshold. -/
theorem criticalBeta_le_of_plusMagnetizationLimit_pos {β : ℝ} (hβ : 0 ≤ β)
    (hm : 0 < plusMagnetizationLimit β) : criticalBeta ≤ β := by
  unfold criticalBeta
  exact csInf_le ⟨0, fun _ h => h.1⟩ ⟨hβ, _, hm, tendsto_boxExpectation_plus_origin hβ⟩

theorem plusMagnetizationLimit_eq_zero_of_lt_criticalBeta {β : ℝ} (hβ : 0 ≤ β)
    (hsub : β < criticalBeta) : plusMagnetizationLimit β = 0 :=
  le_antisymm (le_of_not_gt (fun hm => hsub.not_ge (criticalBeta_le_of_plusMagnetizationLimit_pos hβ hm)))
    (plusMagnetizationLimit_nonneg hβ)

/-- The subcritical plus-boundary magnetization of the actual finite boxes
vanishes as their radii tend to infinity. -/
theorem tendsto_boxExpectation_plus_origin_zero_of_lt_criticalBeta {β : ℝ} (hβ : 0 ≤ β)
    (hsub : β < criticalBeta) :
    Tendsto (fun r => boxExpectation r β .plus (fun σ => localSpin .plus σ 0)) atTop (𝓝 0) := by
  simpa only [plusMagnetizationLimit_eq_zero_of_lt_criticalBeta hβ hsub] using
    tendsto_boxExpectation_plus_origin hβ

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
