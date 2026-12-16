module

public import UniqueCFT.Analysis.Coupling.Cut

/-!
# Coupling weak convergence of countably many readings

Only the pushforwards to real sequences are assumed to converge. The
samples retain the complete original law at each selected index, and
the first coordinate of the underlying product is the prescribed limit.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open Filter MeasureTheory
open scoped Topology unitInterval

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)

theorem exists_coordinate_sample {F : X → ℕ → ℝ} {G : ℕ → Y → ℕ → ℝ}
    (hF : Measurable F) (hG : ∀ n, Measurable (G n))
    (ht : Tendsto (fun n => ν.map (G n)) atTop (𝓝 (μ.map F))) :
    ∃ (s : ℕ → ℕ) (f : ℕ → X × I → Y), StrictMono s ∧
      (∀ n, MeasurePreserving (f n) (μ.toMeasure.prod volume) ν.toMeasure) ∧
      ∀ᵐ z ∂μ.toMeasure.prod volume, ∀ i, Tendsto (fun n => G (s n) (f n z) i) atTop (𝓝 (F z.1 i)) := by
  obtain ⟨c, hd, hc⟩ := exists_cuts (μ.map F).toMeasure
  let q m := cuts c m ∘ F
  let r m n := cuts c m ∘ G n
  have hq (m : ℕ) : Measurable (q m) := (measurable_cuts c m).comp hF
  have hr (m n : ℕ) : Measurable (r m n) := (measurable_cuts c m).comp (hG n)
  have hm m w : Tendsto (fun n => ν.toMeasure (part (r m n) w)) atTop
      (𝓝 (μ.toMeasure (part (q m) w))) := by
    have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht
      (cuts_frontier hc m w)
    have hw := measurableSet_part (measurable_cuts c m) w
    simp only [ProbabilityMeasure.toMeasure_map, Measure.map_apply hF hw,
      Measure.map_apply (hG _) hw] at h
    exact h
  obtain ⟨s, f, hs, hf, he⟩ := exists_agreement μ.toMeasure ν.toMeasure hq hr hm
  refine ⟨s, f, hs, hf, ?_⟩
  filter_upwards [he] with z hz
  exact tendsto_of_cuts hd (u := fun n => G (s n) (f n z)) (x := F z.1) hz

end UniqueCFT.Coupling

end
