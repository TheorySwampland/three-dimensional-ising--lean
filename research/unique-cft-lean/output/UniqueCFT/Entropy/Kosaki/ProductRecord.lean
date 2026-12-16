module

public import UniqueCFT.Entropy.Kosaki.ProductTotal
public import UniqueCFT.Entropy.Kosaki.GermRecord

/-! Reading two finite records on independent samples generates the
closed span of products of the individual record spaces. No positivity
assumption on the masses of atoms is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Set Filter MeasureTheory Submodule

variable {Ω Ξ A B : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    {z : Ω → A} {w : Ξ → B}

theorem recordMap_prod (μ : Measure Ω) (ν : Measure Ξ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hz : Measurable z) (hw : Measurable w) (f : A → ℝ) (g : B → ℝ) :
    recordMap (μ.prod ν) ((hz.comp measurable_fst).prodMk (hw.comp measurable_snd))
      (fun ab => f ab.1 * g ab.2) =
        productVector (recordMap μ hz f) (recordMap ν hw g) := by
  apply Lp.ext
  exact (recordMap_ae _ _ _).trans
    (productVector_ae_of (recordMap_ae μ hz f) (recordMap_ae ν hw g)).symm

theorem recordSpace_prod (μ : Measure Ω) (ν : Measure Ξ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hz : Measurable z) (hw : Measurable w) :
    recordSpace (μ.prod ν) ((hz.comp measurable_fst).prodMk (hw.comp measurable_snd)) =
      productSpace (recordSpace μ hz) (recordSpace ν hw) := by
  classical
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    let l (a : A) (i : A) : ℝ := if i = a then 1 else 0
    let r (a : A) (j : B) := f (a, j)
    have he : f = ∑ a : A, fun ij : A × B => l a ij.1 * r a ij.2 := by
      funext ij
      simp [Finset.sum_apply, l, r]
    rw [he, map_sum]
    exact Submodule.sum_mem _ fun a _ => by
      rw [recordMap_prod μ ν hz hw (l a) (r a)]
      exact productVector_mem ⟨l a, rfl⟩ ⟨r a, rfl⟩
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_of_finiteDimensional _)
    rintro _ ⟨_, ⟨f, rfl⟩, _, ⟨g, rfl⟩, rfl⟩
    exact ⟨_, recordMap_prod μ ν hz hw f g⟩

end UniqueCFT.Entropy.Kosaki
end
