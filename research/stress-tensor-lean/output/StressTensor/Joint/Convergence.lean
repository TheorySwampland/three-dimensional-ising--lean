module

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Simultaneous passage to the limit in a finite product. The probability
space is shared by all insertions. No independence or convergence of
unsmoothed spin configurations is used. -/

@[expose] public section
noncomputable section
namespace StressTensor.Joint

open Filter MeasureTheory
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ι → ℕ → Ω → ℝ} {g : ι → Ω → ℝ}

/-- Select one subsequence on which the whole product converges a.e. -/
theorem product_subsequence (s : Finset ι)
    (ht : ∀ i, TendstoInMeasure P (f i) atTop (g i)) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ᵐ ω ∂P,
      Tendsto (fun j => ∏ i ∈ s, f i (u j) ω) atTop (𝓝 (∏ i ∈ s, g i ω)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, ae_of_all _ fun ω => by simp⟩
  | @insert i s hi ih =>
    obtain ⟨u, hu, ht'⟩ := ih
    obtain ⟨v, hv, he⟩ := ((ht i).comp hu.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨u ∘ v, hu.comp hv, ?_⟩
    filter_upwards [ht', he] with ω hω heω
    simp only [Finset.prod_insert hi]
    exact heω.mul (hω.comp hv.tendsto_atTop)

/-- A uniform cap transfers to the limit even if it only holds on the
tail of the sampling sequence. -/
theorem cap_limit {u : ℕ → Ω → ℝ} {v : Ω → ℝ} {C : ℝ}
    (ht : TendstoInMeasure P u atTop v) (hb : ∀ᶠ j in atTop, ∀ ω, |u j ω| ≤ C) :
    ∀ᵐ ω ∂P, |v ω| ≤ C := by
  obtain ⟨s, hs, he⟩ := ht.exists_seq_tendsto_ae
  filter_upwards [he] with ω hω
  exact le_of_tendsto hω.abs ((hs.tendsto_atTop.eventually hb).mono fun _ h => h ω)

theorem product_tendsto [Fintype ι] [IsFiniteMeasure P]
    (hf : ∀ i j, AEStronglyMeasurable (f i j) P)
    (ht : ∀ i, TendstoInMeasure P (f i) atTop (g i))
    (hb : ∀ i, ∃ C : ℝ, ∀ᶠ j in atTop, ∀ ω, |f i j ω| ≤ C) :
    Tendsto (fun j => ∫ ω, ∏ i, f i j ω ∂P) atTop (𝓝 (∫ ω, ∏ i, g i ω ∂P)) := by
  choose C hC using hb
  have hcap : ∀ᶠ j in atTop, ∀ i ω, |f i j ω| ≤ C i := eventually_all.mpr hC
  apply tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨v,hv,he⟩ := product_subsequence Finset.univ (f := fun i => f i ∘ u)
    (fun i => (ht i).comp hu)
  refine ⟨v, tendsto_integral_filter_of_dominated_convergence
    (fun _ => ∏ i, C i) ?_ ?_ (integrable_const _) he⟩
  · exact Eventually.of_forall fun j =>
      Finset.aestronglyMeasurable_fun_prod _ fun i _ => hf i (u (v j))
  filter_upwards [(hu.comp hv.tendsto_atTop).eventually hcap] with j hj
  exact ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hj i ω

end StressTensor.Joint
end
