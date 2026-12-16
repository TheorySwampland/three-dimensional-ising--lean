module

public import UniqueCFT.Conformal.Probe.LocalWindow
public import UniqueCFT.Lattice.Collision.Bound
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith

/-! Choose the patch width after the lattice collision parameters and
the moment order. It suffices to refine by one fixed integer, independent
of all microscopic indices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Lattice.Collision.Parameter

open Filter Probe Observation.Mixture Observation.Collision
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Topology

universe u

variable {ν : CriticalState} {P C L : ℝ} (p : Parameter.{u} ν P C L)

/-- Every sufficiently small width works for the requested magnetic
weight, pullback cost and moment order. -/
theorem eventually_small_window (W J a : ℝ) :
    ∀ᶠ l in 𝓝[>] (0 : ℝ), ∃ hl : 0 < l, ∃ hδ : l ≤ p.δ,
      amplification a ^ 2 * (W ^ 2 *
        kernelRatio (p.geometry hl hδ).s J p.derivativeConstant) ≤ 1 / 2 := by
  have hk : 0 < kappa p.γ := by unfold kappa; linarith [p.upper]
  have ht : Tendsto (fun l : ℝ => amplification a ^ 2 *
      (W ^ 2 * (J * (p.derivativeConstant * l ^ kappa p.γ) ^ 2))) (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun l : ℝ => l) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h₁ := (h₀.rpow_const_nhds_zero hk).const_mul p.derivativeConstant
    simpa using
      ((((h₁.pow 2).const_mul J).const_mul (W ^ 2)).const_mul (amplification a ^ 2))
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds p.small), ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with l hl hδ he
  exact ⟨hl, hδ, he⟩

/-- In particular, a fixed reciprocal integer suffices. -/
theorem eventually_small_refinement (W J a : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∃ hl : 0 < 1 / (k : ℝ), ∃ hδ : 1 / (k : ℝ) ≤ p.δ,
      amplification a ^ 2 * (W ^ 2 *
        kernelRatio (p.geometry hl hδ).s J p.derivativeConstant) ≤ 1 / 2 := by
  have ht : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat _, ?_⟩
    exact (eventually_gt_atTop 0).mono fun k hk =>
      one_div_pos.mpr (Nat.cast_pos.mpr hk)
  exact ht.eventually (p.eventually_small_window W J a)

end UniqueCFT.Lattice.Collision.Parameter
end
