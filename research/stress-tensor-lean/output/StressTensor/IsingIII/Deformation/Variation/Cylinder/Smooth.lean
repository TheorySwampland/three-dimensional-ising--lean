module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Linarith

/-! A finite-dimensional probability gap persists under a smooth cutoff
equal to one on a compact subset and supported in an open enlargement. -/

@[expose] public section
namespace StressTensor.IsingIII.Deformation.Variation

open MeasureTheory Set
open scoped ContDiff

variable {n : ℕ} {μ ν : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- A compactly supported smooth test separates two finite measures
whose probabilities of a measurable set straddle the two thresholds. -/
theorem exists_smooth_gap {S : Set (Fin n → ℝ)} (hS : MeasurableSet S)
    (hμ : μ.real S < 1 / 4) (hν : 3 / 4 < ν.real S) :
    ∃ G : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧
      (∀ z, |G z| ≤ 1) ∧ (1 : ℝ) / 2 < (∫ z, G z ∂ν) - ∫ z, G z ∂μ := by
  obtain ⟨K,hKS,hK,hνK⟩ := hS.exists_lt_isCompact
    ((ENNReal.ofReal_lt_iff_lt_toReal (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (measure_ne_top ν S)).mpr hν)
  obtain ⟨U,hSU,hU,hμU⟩ := S.exists_isOpen_lt_of_lt _
    ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top μ S)).mpr hμ)
  obtain ⟨V,hV,hKV,hc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  obtain ⟨G,hG,hr,hs,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (hU.inter hV) hK.isClosed (subset_inter (hKS.trans hSU) hKV)
  have hGc : HasCompactSupport G :=
    .of_support_subset_isCompact hc (by rw [hs]; exact inter_subset_right.trans subset_closure)
  have hbounds := range_subset_iff.mp hr
  refine ⟨G,hG,hGc,fun z => (abs_of_nonneg (hbounds z).1).trans_le (hbounds z).2,?_⟩
  have hlo : ν.real K ≤ ∫ z, G z ∂ν := by
    rw [← integral_indicator_one hK.measurableSet]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hK.measurableSet)
      (hG.continuous.integrable_of_hasCompactSupport hGc) ?_
    intro z
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz, (h1 z).mp hz]
      exact le_rfl
    · rw [indicator_of_notMem hz]
      exact (hbounds z).1
  have hhi : (∫ z, G z ∂μ) ≤ μ.real U := by
    rw [← integral_indicator_one hU.measurableSet]
    refine integral_mono (hG.continuous.integrable_of_hasCompactSupport hGc)
      ((integrable_const (1 : ℝ)).indicator hU.measurableSet) ?_
    intro z
    by_cases hz : z ∈ U
    · rw [indicator_of_mem hz]
      exact (hbounds z).2
    · have hn : z ∉ Function.support G := by rw [hs]; exact fun h => hz h.1
      rw [indicator_of_notMem hz, Function.notMem_support.mp hn]
  have hu : μ.real U < 1 / 4 := (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top μ U)).mp hμU
  have hk : 3 / 4 < ν.real K :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) (measure_ne_top ν K)).mp hνK
  linarith only [hlo,hhi,hu,hk]

end StressTensor.IsingIII.Deformation.Variation
