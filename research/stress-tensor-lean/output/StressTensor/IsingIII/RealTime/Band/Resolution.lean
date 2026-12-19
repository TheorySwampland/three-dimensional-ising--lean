module

public import StressTensor.IsingIII.RealTime.Band.Projection

/-! The spectral bands are a complete orthogonal decomposition.
The proof uses strong approximation by compact Schwartz packets
and telescopes strict spectral cutoffs. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Band

open UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain Filter Set
open scoped Real InnerProductSpace Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {n : ℕ} {x : E} {f g : TestLine}

theorem proj_of_ne {m : ℕ} (hne : m ≠ n) (hx : x ∈ space U n) :
    proj U m x = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff _).mpr
    ((Submodule.mem_orthogonal _ _).mpr fun _ hy => ortho hne hy hx)

theorem proj_proj (U : OneParameterUnitaryGroup E) (m n : ℕ) (x : E) :
    proj U m (proj U n x) = if m = n then proj U n x else 0 := by
  split
  · subst m
    exact proj_eq_self (proj_mem U n x)
  · exact proj_of_ne ‹_› (proj_mem U n x)

theorem proj_diff (U : OneParameterUnitaryGroup E) (n : ℕ) (x : E) :
    proj U n x = (low U (n+1)).starProjection x - (low U n).starProjection x := by
  have hle := low_mono U (Nat.le_succ n)
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · refine ⟨(low U (n+1)).sub_mem ((low U (n+1)).starProjection_apply_mem x)
      (hle ((low U n).starProjection_apply_mem x)), ?_⟩
    have h₁ := Submodule.orthogonal_le hle (Submodule.sub_starProjection_mem_orthogonal x)
    have h₂ := (low U n)ᗮ.sub_mem (Submodule.sub_starProjection_mem_orthogonal x) h₁
    rwa [sub_sub_sub_cancel_left] at h₂
  · rw [← sub_add]
    refine (space U n)ᗮ.add_mem
      (Submodule.orthogonal_le inf_le_left (Submodule.sub_starProjection_mem_orthogonal x)) ?_
    exact (Submodule.mem_orthogonal _ _).mpr fun _ hy =>
      (Submodule.mem_orthogonal' _ _).mp hy.2 _ ((low U n).starProjection_apply_mem x)

theorem sum_proj (hU : PositiveSpectrum U) (n : ℕ) (x : E) :
    ∑ i ∈ Finset.range n, proj U i x = (low U n).starProjection x := by
  simp only [proj_diff, Finset.sum_range_sub (fun i => (low U i).starProjection x)]
  have he : (low U 0).starProjection x = 0 := by
    have hm := (low U 0).starProjection_apply_mem x
    exact Submodule.mem_bot ℂ |>.mp (show (low U 0).starProjection x ∈ (⊥ : Submodule ℂ E)
      by exact (low_zero hU).le hm)
  rw [he, sub_zero]

theorem exists_below (hf : HasCompactSupport (f : ℝ → ℂ)) :
    ∃ i : ℕ, Below i f := by
  have hc : Continuous angular := continuous_const.mul continuous_id
  obtain ⟨M, hM⟩ := hf.isCompact.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨i, hi⟩ := exists_nat_gt M
  exact ⟨i, hf, fun p _ hn => (le_trans (le_abs_self _) (hM p (subset_tsupport f hn))).trans_lt hi⟩

theorem total_low (U : OneParameterUnitaryGroup E) :
    ⊤ ≤ (⨆ n : ℕ, low U n).topologicalClosure := by
  intro y _
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
    (packet_tendsto U y) (Eventually.of_forall fun k => ?_)
  obtain ⟨i, hi⟩ := exists_below (compact_cutoff k)
  exact (iSup (low U)).le_topologicalClosure ((le_iSup (low U) i) (mem_low U hi y))

theorem tendsto_proj (hU : PositiveSpectrum U) (x : E) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, proj U i x) atTop (𝓝 x) := by
  simp only [sum_proj hU]
  exact Submodule.starProjection_tendsto_self (low U) (low_mono U) x (total_low U)

theorem orthogonal (U : OneParameterUnitaryGroup E) :
    OrthogonalFamily ℂ (fun i => space U i) (fun i => (space U i).subtypeₗᵢ) :=
  fun _ _ hne a b => ortho hne a.property b.property

theorem norm_sum {v : ℕ → E} (hv : ∀ n, v n ∈ space U n) (s : Finset ℕ) :
    ‖∑ n ∈ s, v n‖ ^ 2 = ∑ n ∈ s, ‖v n‖ ^ 2 :=
  (orthogonal U).norm_sum (fun n => ⟨v n, hv n⟩) s

theorem summable_iff {v : ℕ → E} (hv : ∀ n, v n ∈ space U n) :
    Summable v ↔ Summable fun n => ‖v n‖ ^ 2 :=
  (orthogonal U).summable_iff_norm_sq_summable (fun n => ⟨v n, hv n⟩)

theorem hasSum_norm_sq {v : ℕ → E} (hv : ∀ n, v n ∈ space U n)
    (ht : Tendsto (fun n => ∑ i ∈ Finset.range n, v i) atTop (𝓝 x)) :
    HasSum (fun n => ‖v n‖ ^ 2) (‖x‖ ^ 2) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ => sq_nonneg _) _).mpr
  exact (ht.norm.pow 2).congr fun n => norm_sum hv (Finset.range n)

/-- Parseval's identity for the physical spectral projections. -/
theorem parseval (hU : PositiveSpectrum U) (x : E) :
    HasSum (fun n => ‖proj U n x‖ ^ 2) (‖x‖ ^ 2) :=
  hasSum_norm_sq (fun n => proj_mem U n x) (tendsto_proj hU x)

/-- Unconditional expansion of an arbitrary vector, including the vacuum. -/
theorem hasSum_proj (hU : PositiveSpectrum U) (x : E) :
    HasSum (fun n => proj U n x) x :=
  ((summable_iff (fun n => proj_mem U n x)).mpr (parseval hU x).summable).hasSum_iff_tendsto_nat.mpr
    (tendsto_proj hU x)

theorem eq_of_proj (hU : PositiveSpectrum U) {y : E}
    (h : ∀ n, proj U n x = proj U n y) : x = y :=
  (hasSum_proj hU x).unique (by simpa only [h] using hasSum_proj hU y)

end StressTensor.IsingIII.RealTime.Band
end
