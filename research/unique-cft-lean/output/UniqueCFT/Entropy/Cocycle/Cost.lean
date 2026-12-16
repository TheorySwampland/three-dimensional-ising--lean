module

public import UniqueCFT.Entropy.Cocycle.WeightBasic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Basic

/-! A summable subsequence of information gains controls the total
weighted cost after taking the inner approximation limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Cocycle

open MeasureTheory Filter
open scoped Topology ENNReal

variable {η : ℕ → ℕ → ℝ → ℝ} {I : ℕ → ℕ → ℝ} {N : ℕ → ℝ}

theorem cost_of_gain
    (hcost : ∀ j m, ∫⁻ s, weight s * ENNReal.ofReal (η j m s) ^ 2 ≤ ENNReal.ofReal (I j m))
    (hI : ∀ j, ∀ ε > 0, ∀ᶠ m in atTop, I j m ≤ N j + ε)
    (hN : (∑' j, ENNReal.ofReal (N j)) ≠ ∞) :
    (∑' j, liminf (fun m => ∫⁻ s, weight s * ENNReal.ofReal (η j m s) ^ 2) atTop) ≠ ∞ := by
  refine ne_top_of_le_ne_top hN (tsum_le_tsum fun j => ?_)
  have ht : Tendsto (fun ε : ℝ => N j + ε) (𝓝[>] 0) (𝓝 (N j)) := by
    have he : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using he.const_add (N j)
  apply ge_of_tendsto (ENNReal.tendsto_ofReal ht)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact liminf_le_of_frequently_le' ((hI j ε hε).mono
    fun m hm => (hcost j m).trans (ENNReal.ofReal_le_ofReal hm)).frequently

theorem exists_summable_gain (hN : Tendsto N atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∑' j, ENNReal.ofReal (N (φ j))) ≠ ∞ := by
  have hs : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h (j : ℕ) : ∀ᶠ k in atTop, N k ≤ (1 / 2 : ℝ) ^ j :=
    hN.eventually_le_const (by positivity)
  obtain ⟨φ, hφ, hu⟩ := extraction_forall_of_eventually h
  exact ⟨φ, hφ, ne_top_of_le_ne_top hs.tsum_ofReal_ne_top
    (tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal (hu j))⟩

end UniqueCFT.Entropy.Cocycle
end
