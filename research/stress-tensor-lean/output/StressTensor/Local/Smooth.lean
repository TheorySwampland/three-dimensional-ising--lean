module

public import StressTensor.Local.Mode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The compactly supported smooth modes can be completed in the
physical L² norm. A fixed angular phase is permitted throughout. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local

open Filter MeasureTheory ProbabilityTheory UniqueCFT.Observation
open scoped Topology RealInnerProductSpace

theorem limit_of_approximation {X : Type*} [MetricSpace X] [CompleteSpace X]
    {x : ℕ → X} (h : ∀ ε : ℝ, 0 < ε → ∃ (y : ℕ → X) (l : X),
      Tendsto y atTop (𝓝 l) ∧ ∀ᶠ n in atTop, dist (x n) (y n) ≤ ε) :
    ∃ l : X, Tendsto x atTop (𝓝 l) := by
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr ?_
  intro ε hε
  obtain ⟨y,l,hl,he⟩ := h (ε/4) (by positivity)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hl.cauchySeq (ε/2) (by positivity)
  obtain ⟨K,hK⟩ := eventually_atTop.mp he
  refine ⟨max N K,fun m hm n hn => ?_⟩
  have hm' := hK m ((le_max_right _ _).trans hm)
  have hn' := hK n ((le_max_right _ _).trans hn)
  rw [dist_comm] at hn'
  have hp := hN m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
  exact (dist_triangle _ (y m) _).trans_lt (by
    linarith only [hm', hn', hp, dist_triangle (y m) (y n) (x n)])

section Dense

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]
    [∀ n, InnerProductSpace ℝ (E n)] [∀ n, FiniteDimensional ℝ (E n)]
    [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]
    {p f : ∀ n, E n → ℝ} {A B : ℝ}
    {v : ∀ n, E n} {I : Type*} (u : I → ∀ n, E n)

omit [∀ n, FiniteDimensional ℝ (E n)] [∀ n, BorelSpace (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, InnerProductSpace ℝ (E n)] in
theorem norm_limit_of_samples (hs : ∀ i, ∃ l : ℝ,
    Tendsto (fun n => ‖u i n‖) atTop (𝓝 l))
    (hd : ∀ ε : ℝ, 0 < ε → ∃ i, ∀ᶠ n in atTop, dist (v n) (u i n) ≤ ε) :
    ∃ l : ℝ, Tendsto (fun n => ‖v n‖) atTop (𝓝 l) := by
  apply limit_of_approximation
  intro ε hε
  obtain ⟨i,hi⟩ := hd ε hε
  obtain ⟨l,hl⟩ := hs i
  refine ⟨_,l,hl,hi.mono fun n hn => ?_⟩
  exact (dist_norm_norm_le _ _).trans (by rwa [dist_eq_norm] at hn)

theorem mode_limit_of_samples (a : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : ∀ᶠ n in atTop, IsDensity (stdGaussian (E n)) (p n) ∧
      L2Bound (stdGaussian (E n)) (p n) B ∧
      L2Bound (densityMeasure (stdGaussian (E n)) (p n)) (f n) A)
    (hs : ∀ i, ∃ l : ℝ, Tendsto (fun n =>
      mode (densityMeasure (stdGaussian (E n)) (p n)) (f n) a (u i n)) atTop (𝓝 l))
    (hd : ∀ ε : ℝ, 0 < ε → ∃ i, ∀ᶠ n in atTop, dist (v n) (u i n) ≤ ε) :
    ∃ l : ℝ, Tendsto (fun n =>
      mode (densityMeasure (stdGaussian (E n)) (p n)) (f n) a (v n)) atTop (𝓝 l) := by
  apply limit_of_approximation
  intro ε hε
  have ht : Tendsto (fun δ : ℝ => A * Real.sqrt (B * (2 * δ))) (𝓝[>] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun δ : ℝ => A * Real.sqrt (B * (2 * δ)))
      from by fun_prop).continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)
  obtain ⟨δ,hδ,hδ'⟩ := ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and (ht.eventually_le_const hε)).exists
  obtain ⟨i,hi⟩ := hd δ hδ
  obtain ⟨l,hl⟩ := hs i
  refine ⟨_,l,hl,?_⟩
  filter_upwards [hi,hb] with n hn h
  exact (mode_dist h.1 h.2.1 h.2.2 a _ _).trans
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hn zero_le_two) hB)) hA).trans hδ')

end Dense
end StressTensor.Local
end
