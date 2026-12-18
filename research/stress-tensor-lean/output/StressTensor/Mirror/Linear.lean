module

public import StressTensor.Mirror.Decay

/-! Linear combinations and cubic relabellings preserve the decay exponent.
The constants in the component estimates remain uniform in the matrix test. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open MeasureTheory QFTModel.Ising3D UniqueCFT.Mixing
open UniqueCFT.Report.Spatial (Cube)
open UniqueCFT.Transfer (mem_shell)
open StressTensor.Contact

variable {ν : CriticalState} {F : SpinConfiguration → ℝ} {C : ℝ}
    {ι : Type*} [Fintype ι]

theorem record_closed (a : Cube) (s : ℕ) {x : Site} (hx : x ∈ record s) :
    a.site x ∈ record s := by
  rw [record] at *
  split
  · next h => exact (a.mem_box _ _).mpr (by rwa [ite_eq_left h] at hx)
  next h =>
    rw [ite_eq_right h, mem_shell, sub_zero] at hx
    rw [mem_shell, sub_zero, cube_radius, hx]

theorem Cost.relabel (h : Cost ν F C) (a : Cube) :
    Cost ν (fun σ => F (σ ∘ a.site)) C := by
  refine ⟨fun _ _ he => h.localF _ _ fun i hi => he _ ((a.mem_box _ _).mpr hi), ?_⟩
  intro s H hH
  let J (σ : SpinConfiguration) := H (σ ∘ a.site.symm)
  have hJ : SpinLocal (record s) J :=
    fun _ _ he => hH _ _ fun i hi => he _ (record_closed a⁻¹ s hi)
  have he (σ : SpinConfiguration) : J (σ ∘ a.site) = H σ := by
    apply congrArg H
    funext i
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  have ha := a.spin ν (h.localF.product hJ)
  have hs := a.spin ν hJ.square
  change (∫ σ, F (σ ∘ a.site) * J (σ ∘ a.site) ∂ν.val.toMeasure) = _ at ha
  change (∫ σ, J (σ ∘ a.site) ^ 2 ∂ν.val.toMeasure) = _ at hs
  simp only [he] at ha hs
  rw [ha, rms, hs]
  exact h.upper s J hJ

theorem Cost.smul_le (h : Cost ν F C) (hC : 0 ≤ C) {a M : ℝ} (ha : |a| ≤ M) :
    Cost ν (fun σ => a * F σ) (M * C) := by
  refine ⟨fun σ τ he => congrArg (a * ·) (h.localF σ τ he), ?_⟩
  intro s H hH
  simp only [mul_assoc a, integral_const_mul, abs_mul]
  rw [mul_assoc M]
  have hn : 0 ≤ C * (rms ν H / (max 1 (s : ℝ)) ^ 3) := by unfold rms; positivity
  exact (mul_le_mul_of_nonneg_left (h.upper s H hH) (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_right ha hn)

theorem Cost.sum {f : ι → SpinConfiguration → ℝ} {c : ι → ℝ}
    (h : ∀ i, Cost ν (f i) (c i)) :
    Cost ν (fun σ => ∑ i, f i σ) (∑ i, c i) := by
  refine ⟨fun σ τ he => Finset.sum_congr rfl fun i _ => (h i).localF σ τ he, ?_⟩
  intro s H hH
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => ((h i).localF.product hH).integrable ν.val)]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (h i).upper s H hH)

theorem CubicDecay.relabel (h : CubicDecay ν F) (a : Cube) :
    CubicDecay ν (fun σ => F (σ ∘ a.site)) := by
  obtain ⟨C, hp, hc⟩ := h
  exact ⟨C, hp, hc.relabel a⟩

theorem CubicDecay.smul (h : CubicDecay ν F) (a : ℝ) :
    CubicDecay ν (fun σ => a * F σ) := by
  obtain ⟨C, hp, hc⟩ := h
  exact ⟨(|a|+1) * C, by positivity, hc.smul_le hp.le (le_add_of_nonneg_right zero_le_one)⟩

theorem CubicDecay.sum [Nonempty ι] {f : ι → SpinConfiguration → ℝ}
    (h : ∀ i, CubicDecay ν (f i)) :
    CubicDecay ν (fun σ => ∑ i, f i σ) := by
  choose c hp hc using h
  exact ⟨∑ i, c i, Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty, Cost.sum hc⟩

end StressTensor.Mirror
end
