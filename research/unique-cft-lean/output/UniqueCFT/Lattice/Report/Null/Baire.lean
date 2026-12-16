module

public import UniqueCFT.Lattice.Report.Null.Metric
public import Mathlib.Analysis.LocallyConvex.Barrelled

/-! Continuous limits of linear maps on a closed space of readings.
Completeness is inherited from the countable product realization. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open Filter Topology TopologicalSpace
open scoped Classical Topology

variable {Y : Type}

theorem local_complete (Y : Type) :
    let _ := localTopology Y
    IsCompletelyMetrizableSpace ↥(localized Y) := by
  intro
  exact (profile_embedding Y).IsCompletelyMetrizableSpace

theorem rapid_tendsto {u : ℕ → ↥(localized Y)} {x : ↥(localized Y)}
    (h : (localRapid Y).Tends u x) :
    let _ := localTopology Y
    Tendsto u atTop (𝓝 x) := by
  intro
  refine ((local_withSeminorms Y).tendsto_nhds _ _).mpr fun p ε he => ?_
  obtain ⟨C,hC,hc⟩ := h 1 p
  obtain ⟨m,hm⟩ := exists_nat_gt (C/ε)
  filter_upwards [eventually_ge_atTop m] with k hk
  have hb : 0 < (1+(k:ℝ)) := by positivity
  refine lt_of_le_of_lt (gauge_le p (u k-x) (div_nonneg hC hb.le) fun z => ?_) ?_
  · rw [le_div_iff₀' hb]
    simpa only [pow_one] using hc k z
  rw [div_lt_iff₀ hb,mul_comm]
  exact (div_lt_iff₀ he).mp (hm.trans_le ((Nat.cast_le.mpr hk).trans
    (le_add_of_nonneg_left zero_le_one)))

private theorem continuous_limit {S T : Type} [AddCommGroup S] [Module ℝ S] [TopologicalSpace S]
    [AddCommGroup T] [Module ℝ T] [TopologicalSpace T]
    [IsTopologicalAddGroup S] [IsTopologicalAddGroup T] [PolynormableSpace ℝ T]
    [ContinuousSMul ℝ S] [BaireSpace S] [T2Space T]
    (u : ℕ → S →ₗ[ℝ] T) (f : S → T) (hu : ∀ n, Continuous (u n))
    (hf : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))) : Continuous f := by
  let _ := IsTopologicalAddGroup.rightUniformSpace S
  let _ := IsTopologicalAddGroup.rightUniformSpace T
  have : IsUniformAddGroup S := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup T := isUniformAddGroup_of_addCommGroup
  let g (n : ℕ) : S →L[ℝ] T := ⟨u n,hu n⟩
  have hg : Tendsto (fun n x => g n x) atTop (𝓝 f) := tendsto_pi_nhds.mpr hf
  exact (continuousLinearMapOfTendsto g hg).continuous

theorem closed_limit (N : Submodule ℝ ↥(localized Y)) :
    let _ := localTopology Y
    IsClosed (N : Set ↥(localized Y)) →
    ∀ (u : ℕ → ↥N →ₗ[ℝ] ↥(localized Y)) (f : ↥N → ↥(localized Y)),
      (∀ n, Continuous (u n)) → (∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))) →
      Continuous f := by
  intro _ hN u f hu hf
  have : IsCompletelyMetrizableSpace ↥(localized Y) := local_complete Y
  have : IsCompletelyMetrizableSpace ↥N := hN.isCompletelyMetrizableSpace
  have : PolynormableSpace ℝ ↥(localized Y) := local_polynormable Y
  have : IsTopologicalAddGroup ↥(localized Y) := (local_withSeminorms Y).isTopologicalAddGroup
  exact continuous_limit u f hu hf

end UniqueCFT.Report.Null
end
