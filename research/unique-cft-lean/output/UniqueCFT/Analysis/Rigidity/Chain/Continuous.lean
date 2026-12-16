module

public import UniqueCFT.Analysis.Rigidity.Chain.Scale
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.NormNum

/-! Averaging a monotone modulus over dilations between one and
two gives a continuous monotone majorant, still vanishing at zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open Filter MeasureTheory intervalIntegral
open scoped Topology

variable {σ : ℝ → ℝ}

theorem Modulus.majorant (h : Modulus σ) :
    ∃ τ : ℝ → ℝ, Modulus τ ∧ Continuous τ ∧ ∀ t, σ t ≤ τ t := by
  let τ (t : ℝ) := ∫ s in (1:ℝ)..2, σ (s*t)
  have h₁ : (1:ℝ) ≤ 2 := by norm_num
  have h₀ : σ 0 = 0 :=
    tendsto_nhds_unique (show Tendsto (fun _ : ℝ => σ 0) (𝓝 0) (𝓝 (σ 0))
      from tendsto_const_nhds) (h.tendsto.comp tendsto_const_nhds)
  have hI (t : ℝ) : IntervalIntegrable (fun s => σ (s*t)) volume 1 2 := by
    rcases le_total 0 t with ht|ht
    · exact Monotone.intervalIntegrable (fun _ _ he =>
        h.mono (mul_le_mul_of_nonneg_right he ht))
    exact Antitone.intervalIntegrable (fun _ _ he =>
      h.mono (mul_le_mul_of_nonpos_right he ht))
  have hN (t) : 0 ≤ τ t := integral_nonneg_of_forall h₁ (fun _ => h.nonneg _)
  have hm : Monotone τ := by
    intro s t hst
    exact integral_mono_on h₁ (hI s) (hI t)
      (fun _ hx => h.mono (mul_le_mul_of_nonneg_left hst (zero_le_one.trans hx.1)))
  have hconst (r : ℝ) : (∫ _ in (1:ℝ)..2, σ r) = σ r := by
    rw [intervalIntegral.integral_const,smul_eq_mul]
    norm_num
  have he (t) : τ t ≤ σ (2*|t|) := by
    rw [← hconst]
    exact integral_mono_on h₁ (hI t) intervalIntegrable_const fun s hs =>
      h.mono ((mul_le_mul_of_nonneg_left (le_abs_self t) (zero_le_one.trans hs.1)).trans
        (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)))
  have ht : Tendsto τ (𝓝 0) (𝓝 0) := by
    have hL : Tendsto (fun t : ℝ => 2*|t|) (𝓝 0) (𝓝 0) := by
      simpa only [id_eq,abs_zero,mul_zero] using
        ((tendsto_id (α := ℝ) (x := 𝓝 0)).abs.const_mul 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h.tendsto.comp hL) hN he
  refine ⟨τ,⟨hN,hm,ht⟩,continuous_iff_continuousAt.mpr ?_,?_⟩
  · intro t
    by_cases hz : t = 0
    · subst t
      have hτ : τ 0 = 0 := by simp [τ,h₀]
      rw [ContinuousAt,hτ]
      exact ht
    let F (x : ℝ) := ∫ s in (0:ℝ)..x, σ s
    have hf : Continuous F := continuous_primitive (fun _ _ => h.mono.intervalIntegrable) 0
    have hh : ContinuousAt (fun u => u⁻¹ * (F (2*u) - F u)) t :=
      (continuousAt_id.inv₀ hz).mul ((hf.comp (continuous_const.mul continuous_id')).sub hf).continuousAt
    apply hh.congr
    filter_upwards [eventually_ne_nhds hz] with x hx
    dsimp only [F,τ]
    rw [integral_comp_mul_right σ hx,one_mul,smul_eq_mul,
      integral_interval_sub_left h.mono.intervalIntegrable h.mono.intervalIntegrable]
  intro t
  rcases le_total 0 t with hp|hp
  · rw [← hconst]
    exact integral_mono_on h₁ intervalIntegrable_const (hI t) fun s hs =>
      h.mono (le_mul_of_one_le_left hp hs.1)
  exact (h.mono hp).trans (h₀.trans_le (hN t))

end UniqueCFT.Rigidity.Chain
end
