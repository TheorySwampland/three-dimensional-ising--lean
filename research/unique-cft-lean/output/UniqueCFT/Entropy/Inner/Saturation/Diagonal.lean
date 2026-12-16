module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Simultaneous extraction for countably many local errors. Both the active
radius interval and the bound on the error may depend on the probe. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Saturation

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem extract_single {f : ℕ → X → ℝ}
    (hi : ∀ j, Integrable (f j) μ) (hn : ∀ j x, 0 ≤ f j x)
    (ht : Tendsto (fun j => ∫ x, f j x ∂μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ, Tendsto (fun j => f (φ j) x) atTop (𝓝 0) := by
  have ht' := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at ht'
  have hm : TendstoInMeasure μ f atTop 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    refine ht'.congr fun j => ?_
    rw [sub_zero, eLpNorm_one_eq_lintegral_eNorm (hi j).aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal (hi j) (.of_forall (hn j))]
    exact lintegral_congr fun x => (Real.eNorm_of_nonneg (hn j x)).symm
  exact hm.exists_seq_tendsto_ae

/-- A single subsequence makes all the nonnegative errors vanish almost
everywhere. No common integrable majorant, or finite measure, is required. -/
theorem extract [Countable ι] {f : ι → ℕ → X → ℝ}
    (hi : ∀ i, ∀ᶠ j in atTop, Integrable (f i j) μ)
    (hn : ∀ i j x, 0 ≤ f i j x)
    (ht : ∀ i, Tendsto (fun j => ∫ x, f i j x ∂μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂μ, ∀ i, Tendsto (fun j => f i (φ j) x) atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty ι with h|h
  · exact ⟨id, strictMono_id, .of_forall fun _ i => isEmptyElim i⟩
  obtain ⟨e,he⟩ := (countable_univ (α := ι)).exists_eq_range univ_nonempty
  let g (n j : ℕ) (x : X) := ∑ k ∈ Finset.range n, f (e k) j x
  have hg (n j x) : 0 ≤ g n j x := Finset.sum_nonneg fun k _ => hn (e k) j x
  have hev (n : ℕ) : ∀ᶠ j in atTop, Integrable (g n j) μ ∧
      (∫ x, g n j x ∂μ) < 1 / ((n : ℝ) + 1) := by
    have hsum := tendsto_finsetSum (Finset.range n) (fun k _ => ht (e k))
    simp only [Finset.sum_const_zero] at hsum
    have hfi : ∀ᶠ j in atTop, ∀ k ∈ Finset.range n, Integrable (f (e k) j) μ :=
      (eventually_all_finset _).mpr fun k _ => hi (e k)
    filter_upwards [hfi, hsum.eventually (gt_mem_nhds
      (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))] with j hj hlt
    refine ⟨integrable_finsetSum _ hj, ?_⟩
    rwa [show (∫ x, g n j x ∂μ) = _ from integral_finsetSum _ hj]
  obtain ⟨ψ,hψ,hgψ⟩ := extraction_forall_of_eventually hev
  have hlim : Tendsto (fun n => ∫ x, g n (ψ n) x ∂μ) atTop (𝓝 0) :=
    squeeze_zero (fun n => integral_nonneg (hg n (ψ n))) (fun n => (hgψ n).2.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨τ,hτ,hx⟩ := extract_single (f := fun n => g n (ψ n))
    (fun n => (hgψ n).1) (fun n => hg n (ψ n)) hlim
  refine ⟨ψ ∘ τ, hψ.comp hτ, ?_⟩
  filter_upwards [hx] with x hx'
  intro i
  obtain ⟨k,rfl⟩ := (show i ∈ range e from he ▸ mem_univ i)
  refine squeeze_zero' (.of_forall fun n => hn _ _ _) ?_ hx'
  filter_upwards [hτ.tendsto_atTop.eventually (eventually_gt_atTop k)] with n hn'
  exact Finset.single_le_sum (f := fun l => f (e l) (ψ (τ n)) x)
    (fun l _ => hn _ _ _) (Finset.mem_range.mpr hn')

/-- The local version has no integrability requirement outside the
measurable domain attached to each test. -/
theorem extract_on [Countable ι] {f : ι → ℕ → X → ℝ} {U : ι → Set X}
    (hm : ∀ i, MeasurableSet (U i))
    (hi : ∀ i, ∀ᶠ j in atTop, IntegrableOn (f i j) (U i) μ)
    (hn : ∀ i j x, 0 ≤ f i j x)
    (ht : ∀ i, Tendsto (fun j => ∫ x in U i, f i j x ∂μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ, ∀ i, x ∈ U i →
      Tendsto (fun j => f i (φ j) x) atTop (𝓝 0) := by
  let g (i : ι) (j : ℕ) := (U i).indicator (f i j)
  have hgi (i : ι) : ∀ᶠ j in atTop, Integrable (g i j) μ :=
    (hi i).mono fun _ hj => hj.integrable_indicator (hm i)
  have hgn (i : ι) (j : ℕ) (x : X) : 0 ≤ g i j x :=
    Set.indicator_nonneg (fun y _ => hn i j y) x
  have hgt (i : ι) : Tendsto (fun j => ∫ x, g i j x ∂μ) atTop (𝓝 0) :=
    (ht i).congr fun j => (integral_indicator (hm i)).symm
  obtain ⟨φ,hφ,hx⟩ := extract hgi hgn hgt
  refine ⟨φ,hφ,?_⟩
  filter_upwards [hx] with x hx
  exact fun i hi => (hx i).congr fun _ => indicator_of_mem hi _

end UniqueCFT.Entropy.Sweep.Inner.Saturation
end
