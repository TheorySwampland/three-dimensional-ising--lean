module

public import UniqueCFT.Entropy.Kosaki.ProductInf
public import UniqueCFT.Entropy.Kosaki.GermSup

/-! Joint local information of two independent factors. The raw
sigma-algebras are not completed before the descending intersection.
The conclusion is equality of closed spaces of almost everywhere
measurable functions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Set MeasureTheory Submodule

variable {Ω Ξ : Type*} {M M' : MeasurableSpace Ω} {N N' : MeasurableSpace Ξ}

theorem prod_sigma_mono (h : M ≤ M') (k : N ≤ N') :
    M.prod N ≤ M'.prod N' :=
  sup_le_sup (MeasurableSpace.comap_mono h) (MeasurableSpace.comap_mono k)

variable [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem productVector_local {u : Lp ℝ 2 μ} {v : Lp ℝ 2 ν}
    (hu : u ∈ lpMeas ℝ ℝ M 2 μ) (hv : v ∈ lpMeas ℝ ℝ N 2 ν) :
    productVector u v ∈ lpMeas ℝ ℝ (M.prod N) 2 (μ.prod ν) := by
  obtain ⟨f, hf, he⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hu
  obtain ⟨g, hg, he'⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hv
  have hm : Measurable[M.prod N] (fun ω : Ω × Ξ => f ω.1 * g ω.2) := by
    let := M
    let := N
    exact (hf.measurable.comp measurable_fst).mul (hg.measurable.comp measurable_snd)
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨_, hm.stronglyMeasurable, productVector_ae_of he he'⟩

theorem lpMeas_prod (μ : Measure Ω) (ν : Measure Ξ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hm : M ≤ mΩ) (hn : N ≤ mΞ) :
    lpMeas ℝ ℝ (M.prod N) 2 (μ.prod ν) =
      productSpace (lpMeas ℝ ℝ M 2 μ) (lpMeas ℝ ℝ N 2 ν) := by
  have hp := prod_sigma_mono hm hn
  refine le_antisymm ?_ (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (isClosed_aestronglyMeasurable hp))
  · refine lpMeas_le_of_pi hp (@generateFrom_prod _ _ M N) (@isPiSystem_prod _ _ M N)
      ⟨univ, @MeasurableSet.univ _ M, univ, @MeasurableSet.univ _ N, univ_prod_univ⟩ ?_
    rintro _ ⟨s, hs, t, ht, rfl⟩ _
    rw [← productVector_indicator (hm s hs) (hn t ht)]
    exact productVector_mem (mem_lpMeas_indicatorConstLp hm hs _)
      (mem_lpMeas_indicatorConstLp hn ht _)
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    exact productVector_local hu hv

theorem lpMeas_prod_iInf (μ : Measure Ω) (ν : Measure Ξ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {m : ℕ → MeasurableSpace Ω} {n : ℕ → MeasurableSpace Ξ}
    (hm : ∀ k, m k ≤ mΩ) (hn : ∀ k, n k ≤ mΞ) (h : Antitone m) (g : Antitone n) :
    (⨅ k, lpMeas ℝ ℝ ((m k).prod (n k)) 2 (μ.prod ν)) =
      lpMeas ℝ ℝ ((⨅ k, m k).prod (⨅ k, n k)) 2 (μ.prod ν) := by
  have hM : (⨅ k, m k) ≤ mΩ := (iInf_le m 0).trans (hm 0)
  have hN : (⨅ k, n k) ≤ mΞ := (iInf_le n 0).trans (hn 0)
  let : ∀ k, Fact (m k ≤ mΩ) := fun k => ⟨hm k⟩
  let : ∀ k, Fact (n k ≤ mΞ) := fun k => ⟨hn k⟩
  let : Fact ((⨅ k, m k) ≤ mΩ) := ⟨hM⟩
  let : Fact ((⨅ k, n k) ≤ mΞ) := ⟨hN⟩
  rw [lpMeas_prod μ ν hM hN]
  simp_rw [fun k => lpMeas_prod μ ν (hm k) (hn k)]
  exact productSpace_iInf (fun _ _ hxy => lpMeas_mono μ (h hxy))
    (fun _ _ hxy => lpMeas_mono ν (g hxy))
    (lpMeas_iInf μ hm h).symm (lpMeas_iInf ν hn g).symm

end UniqueCFT.Entropy.Kosaki
end
