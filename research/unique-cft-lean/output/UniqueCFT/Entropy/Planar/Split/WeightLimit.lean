module

public import UniqueCFT.Entropy.Planar.Split.WeightWeak
public import UniqueCFT.Entropy.Planar.Split.WeightCell
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2

/-!
# Order bounds and weighted set integrals pass to a weak limit
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.SplitWeight

open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

variable {α : Type*} {E : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {q w : α → ℝ} {l r : ℝ}

theorem Admissible.vector (hw : Admissible μ E l r w) (he : E ≤ m₀) (hr : 0 < r) :
    ∃ v ∈ lpMeas ℝ ℝ E 2 μ, ‖v‖ ≤ upperBound l r ∧ v =ᵐ[μ] w := by
  have hb : ∀ᵐ x ∂μ, ‖w x‖ ≤ upperBound l r := by
    filter_upwards [hw.interval] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg ((one_div_pos.mpr hr).le.trans hx.1)]
    exact hx.2
  have hl : MemLp w 2 μ := MemLp.of_bound (hw.visible.mono he) _ hb
  refine ⟨hl.toLp _, mem_lpMeas_iff_aestronglyMeasurable.mpr
    (hw.visible.congr hl.coeFn_toLp.symm), ?_, hl.coeFn_toLp⟩
  have hb' : ∀ᵐ x ∂μ, ‖hl.toLp _ x‖ ≤ upperBound l r := by
    filter_upwards [hl.coeFn_toLp, hb] with x hx hx'
    rwa [hx]
  have hp : 0 ≤ upperBound l r := (one_div_pos.mpr hr).le.trans (le_max_right _ _)
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hp hb'

variable {ι : Type*} {p : Filter ι} {f : ι → α → ℝ} {u : ι → Lp ℝ 2 μ} {v : Lp ℝ 2 μ}

theorem weak_integral (hu : ∀ i, u i =ᵐ[μ] f i)
    (ht : ∀ x : Lp ℝ 2 μ, Tendsto (fun i => ⟪u i,x⟫) p (𝓝 ⟪v,x⟫))
    (hq : RecordBound μ m₀ q) (s : Set α) (hs : MeasurableSet s) :
    Tendsto (fun i => ∫ x in s, f i x * q x ∂μ) p (𝓝 (∫ x in s, v x * q x ∂μ)) := by
  have hw := hq.indicator hs
  obtain ⟨B,hB⟩ := hw.bound
  have hm : MemLp (s.indicator q) 2 μ := MemLp.of_bound hw.measurable B
    (hB.mono fun x hx => (Real.norm_eq_abs _).trans_le hx)
  have he (a : Lp ℝ 2 μ) (b : α → ℝ) (ha : a =ᵐ[μ] b) :
      ⟪a,hm.toLp _⟫ = ∫ x in s, b x * q x ∂μ := by
    rw [L2.inner_def, ← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards [ha,hm.coeFn_toLp] with x hx hx'
    rw [hx, hx', Real.inner_apply]
    by_cases h : x ∈ s <;> simp [h]
  have h := ht (hm.toLp _)
  rw [he v v EventuallyEq.rfl] at h
  exact h.congr fun i => he _ _ (hu i)

theorem weak_interval [p.NeBot] (hu : ∀ i, u i =ᵐ[μ] f i)
    (ht : ∀ x : Lp ℝ 2 μ, Tendsto (fun i => ⟪u i,x⟫) p (𝓝 ⟪v,x⟫))
    (hf : ∀ i, Admissible μ E l r (f i)) :
    ∀ᵐ x ∂μ, 1/r ≤ v x ∧ v x ≤ upperBound l r := by
  have h₀ : RecordBound μ m₀ (fun _ => (1 : ℝ)) :=
    ⟨aestronglyMeasurable_const,1,.of_forall fun _ => abs_one.le⟩
  have h (s : Set α) (hs : MeasurableSet s) :
      Tendsto (fun i => ∫ x in s, f i x ∂μ) p (𝓝 (∫ x in s, v x ∂μ)) := by
    simpa only [mul_one] using weak_integral hu ht h₀ s hs
  have hv := (Lp.memLp v).integrable (by norm_num)
  have hi (i) : Integrable (f i) μ := ((Lp.memLp (u i)).integrable (by norm_num)).congr (hu i)
  have h₁ : (fun _ => 1/r) ≤ᵐ[μ] v := by
    refine ae_le_of_forall_setIntegral_le (integrable_const _) hv fun s hs _ => ?_
    exact ge_of_tendsto' (h _ hs) fun i => integral_mono_ae
      (integrable_const _) (hi i).integrableOn (ae_restrict_of_ae
        ((hf i).interval.mono fun _ hx => hx.1))
  have h₂ : v ≤ᵐ[μ] (fun _ => upperBound l r) := by
    refine ae_le_of_forall_setIntegral_le hv (integrable_const _) fun s hs _ => ?_
    exact le_of_tendsto' (h _ hs) fun i => integral_mono_ae
      (hi i).integrableOn (integrable_const _) (ae_restrict_of_ae
        ((hf i).interval.mono fun _ hx => hx.2))
  exact h₁.and h₂

end UniqueCFT.Entropy.Planar.SplitWeight
end
