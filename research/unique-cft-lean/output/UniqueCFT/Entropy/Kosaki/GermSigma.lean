module

public import UniqueCFT.Entropy.Kosaki.GermWitness

/-! Decreasing local information and L². A countable descending
family has a single version of each common measurable observable.
No completeness hypothesis on the sigma-algebras is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter MeasureTheory Submodule

variable {Ω : Type*} {M N : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ → MeasurableSpace Ω}

theorem lpMeas_mono (μ : Measure Ω) (h : M ≤ N) :
    lpMeas ℝ ℝ M 2 μ ≤ lpMeas ℝ ℝ N 2 μ := by
  intro f hf
  obtain ⟨g, hg, he⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hf
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨g, hg.mono h, he⟩

/-- Replace every finite prefix by zero before taking the limsup.
The resulting version is measurable even for the raw intersection. -/
theorem ae_measurable_iInf {f : Ω → ℝ} (h : Antitone m)
    (hf : ∀ k, AEStronglyMeasurable[m k] f μ) :
    AEStronglyMeasurable[⨅ k, m k] f μ := by
  let g (k : ℕ) := (hf k).mk f
  let F (ω : Ω) := limsup (fun k => g k ω) atTop
  have hm (j : ℕ) : Measurable[m j] F := by
    let t (k : ℕ) := if j ≤ k then g k else fun _ => (0 : ℝ)
    have ht (k : ℕ) : Measurable[m j] (t k) := by
      unfold t
      split
      · next hk => exact ((hf k).stronglyMeasurable_mk.mono (h hk)).measurable
      · exact measurable_const
    have he : F = fun ω => limsup (fun k => t k ω) atTop := by
      funext ω
      refine limsup_congr ?_
      filter_upwards [eventually_ge_atTop j] with k hk
      simp [t, hk]
    rw [he]
    exact Measurable.limsup ht
  have hF : Measurable[⨅ k, m k] F :=
    fun _ hs => MeasurableSpace.measurableSet_iInf.mpr fun k => hm k hs
  refine ⟨F, hF.stronglyMeasurable, ?_⟩
  filter_upwards [ae_all_iff.mpr (fun k => (hf k).ae_eq_mk)] with ω hω
  change f ω = limsup (fun k => g k ω) atTop
  rw [show (fun k => g k ω) = fun _ => f ω from funext fun k => (hω k).symm, limsup_const]

theorem lpMeas_iInf (μ : Measure Ω) (_hm : ∀ k, m k ≤ mΩ) (h : Antitone m) :
    lpMeas ℝ ℝ (⨅ k, m k) 2 μ = ⨅ k, lpMeas ℝ ℝ (m k) 2 μ := by
  refine le_antisymm (le_iInf fun k => lpMeas_mono μ (iInf_le _ k)) ?_
  intro f hf
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr (ae_measurable_iInf h fun k =>
    mem_lpMeas_iff_aestronglyMeasurable.mp ((Submodule.mem_iInf _).mp hf k))

end UniqueCFT.Entropy.Kosaki
end
