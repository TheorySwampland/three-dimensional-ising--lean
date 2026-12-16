module

public import UniqueCFT.Conformal.Probe.Interpolation.Regular
public import UniqueCFT.Conformal.Probe.Interpolation.Tail
public import UniqueCFT.Conformal.Probe.Limit
import Mathlib.Tactic.Positivity

/-! Endpoint tails, pointwise control on compact subsets, and the
integrated spatial derivative give an estimate on the whole patch. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe.Patch

open Set MeasureTheory MeasureTheory.Measure Observation.Collision Filter Topology

variable {I ι : Type*} [Fintype I] [DecidableEq I]
  {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
  {D U : Set (I → ℝ)} {f g : (I → ℝ) → (I → ℝ)}
  {A B : (I → ℝ) → (I → ℝ) →L[ℝ] (I → ℝ)}
  {H E : ℝ} {n : ℕ} {l : Filter ι} {h : ι → ℝ}
  (μ : Measure (I → ℝ)) [IsAddHaarMeasure μ]
  {ρ : ∀ i, Measure (Y i)}
  {F : ∀ i, Y i → (Fin n → I → ℝ) → ℝ}
  (P : Patch D U f g A B H)

include P

theorem interior_estimate (hp : ∀ᶠ i in l, 0 < h i) (hh : Tendsto h l (𝓝 0))
    (hi : ∀ᶠ i in l, MemLp (fun z => F i z.1 z.2) 2
      ((ρ i).prod (locations (μ.restrict (f '' U)) n)))
    (hs : SmallTails l ρ (μ.restrict (f '' U)) (f '' U) F)
    (hlocal : ∀ᶠ i in l, ∀ y, LocallyIntegrable (F i y) (locations μ n))
    (hmod : ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ i in l, ∀ y, KernelModulus (f '' U) r C (h i) (F i y))
    (hb : ∀ r : ℝ, 0 < r → ∀ᶠ i in l, Budget (ρ i)
      ((locations μ n).restrict (region (f '' U) n r))
      (h i) (axes axis) (rates (velocity U f g)) (F i) E) :
    InteriorEstimate l ρ (locations μ n) (univ.pi (fun _ => U))
      h (axes axis) (rates (velocity U f g)) (positions (line f g)) F
      (((2 : ℝ) ^ Module.finrank ℝ (I → ℝ)) ^ n) E := by
  intro ε hε
  obtain ⟨r, hr, ht⟩ := P.select_buffer μ hi hs hε
  have hr' : 0 < r / 8 := by positivity
  have hr'' : 0 < r / 32 := by positivity
  have hH := P.interpolation.nonneg
  obtain ⟨C, hC, hm⟩ := hmod _ hr'
  refine ⟨safe U n r, region (f '' U) n (r / 8), r / 32, 2 * C + 2 * H,
    measurable_safe _ _ _, safe_subset hr, hr'', by positivity, P.motion μ hr n, ?_⟩
  filter_upwards [hp, hh.eventually (gt_mem_nhds hr''), ht, hlocal, hm, hb _ hr']
    with i hpi hhi hti hli hmi hbi
  refine ⟨?_, ?_, hbi⟩
  · unfold locations
    rw [Measure.restrict_pi_pi]
    exact hti
  · filter_upwards [quasiMeasurePreserving_snd.ae (ae_restrict_mem (measurable_safe U n r))]
      with z hz
    exact P.regular hr hpi hhi.le (hli z.1) (hmi z.1) hz

end UniqueCFT.Probe.Patch
end
