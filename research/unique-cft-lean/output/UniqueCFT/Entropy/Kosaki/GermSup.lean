module

public import UniqueCFT.Entropy.Kosaki.GermSigma
public import UniqueCFT.Entropy.Kosaki.ProductTotal

/-! Increasing local information generates the closed span of all
finite-stage L² spaces. The proof uses only indicators of a generating
intersection system. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Set MeasureTheory Submodule
open scoped ENNReal RealInnerProductSpace

variable {Ω : Type*} {M : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]

theorem lpMeas_le_of_pi {P : Submodule ℝ (Lp ℝ 2 μ)} [P.HasOrthogonalProjection]
    {S : Set (Set Ω)} (hm : M ≤ mΩ) (hg : MeasurableSpace.generateFrom S = M)
    (hp : IsPiSystem S) (hu : univ ∈ S)
    (h : ∀ s ∈ S, ∀ hs : MeasurableSet s,
      indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ) ∈ P) :
    lpMeas ℝ ℝ M 2 μ ≤ P := by
  have hz (g : Lp ℝ 2 μ) (hgp : g ∈ Pᗮ) (s : Set Ω) (hs : MeasurableSet[M] s) :
      ∫ ω in s, g ω ∂μ = 0 := by
    refine setIntegral_zero_of_pi ((Lp.memLp g).integrable (by norm_num)) hm hg hp hu ?_ s hs
    intro t ht
    have ht' : MeasurableSet[M] t := hg ▸ MeasurableSpace.measurableSet_generateFrom ht
    rw [← L2.inner_indicatorConstLp_one (hm t ht') (measure_ne_top μ t)]
    exact (Submodule.mem_orthogonal P _).mp hgp _ (h t ht _)
  intro f hf
  let : Fact (M ≤ mΩ) := ⟨hm⟩
  refine Lp.induction_stronglyMeasurable hm (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (fun v => v ∈ P) ?_ ?_ ?_ f (mem_lpMeas_iff_aestronglyMeasurable.mp hf)
  · intro c s hs hμ
    change indicatorConstLp 2 (hm s hs) hμ.ne c ∈ P
    rw [← P.orthogonal_orthogonal]
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro g hg
    rw [L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ, hz g hg _ hs, inner_zero_right]
  · intro u v _ _ _ _ _ hu hv
    exact P.add_mem hu hv
  · have hc : IsClosed (P : Set (Lp ℝ 2 μ)) := by
      rw [← P.orthogonal_orthogonal]
      exact Submodule.isClosed_orthogonal _
    exact hc.preimage continuous_subtypeVal

theorem lpMeas_iSup (μ : Measure Ω) [IsFiniteMeasure μ]
    {m : ℕ → MeasurableSpace Ω} (hm : ∀ k, m k ≤ mΩ) (h : Monotone m) :
    lpMeas ℝ ℝ (⨆ k, m k) 2 μ = (⨆ k, lpMeas ℝ ℝ (m k) 2 μ).topologicalClosure := by
  have hs := iSup_le hm
  refine le_antisymm ?_ (Submodule.topologicalClosure_minimal _
    (iSup_le fun k => lpMeas_mono μ (le_iSup m k)) (isClosed_aestronglyMeasurable hs))
  refine lpMeas_le_of_pi hs (MeasurableSpace.generateFrom_iUnion_measurableSet m)
    (isPiSystem_iUnion_of_monotone _ (fun k => @MeasurableSpace.isPiSystem_measurableSet Ω (m k))
      (fun _ _ hle t ht => h hle t ht))
    (Set.mem_iUnion.mpr ⟨0, @MeasurableSet.univ _ (m 0)⟩) ?_
  intro s hs' _
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hs'
  exact Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem k
    (mem_lpMeas_indicatorConstLp (hm k) hk _))

end UniqueCFT.Entropy.Kosaki
end
