module

public import UniqueCFT.Conformal.Domain.Thermal
public import UniqueCFT.Conformal.Diamond.Small

/-! Conversion of the two generator estimates to the skew-generator
readings for the shrinking diamond. The input field norm enters only
once, at the original scale of the observable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Filter MeasureTheory
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {U : OneParameterUnitaryGroup E} {M : ModularAction E}
variable {P : Resolution M} {S : Heat U} {f : ℝ → ℝ} {h A c Δ : ℝ} {x : E}

/-- The three estimates for a real-time smoothing at width h. -/
theorem power_window (ht : ThermalTail P S f h x (A * h ^ (-Δ)) c)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hh : 0 < h) (hx : ‖x‖ ≤ A * h ^ (-Δ)) (hc₀ : 0 < c) :
    ‖window U f h x‖ ≤ ((∫ s : ℝ, |f s|) * A) * h ^ (-Δ) ∧
    ‖Complex.I • energy U (window U f h x)‖ ≤
      ((∫ s : ℝ, |deriv f s|) * A) * h ^ (-1 - Δ) ∧
    ‖M.J (window U f h x)‖ ≤ (modularCost c f * A) * h ^ (-Δ) := by
  refine ⟨(norm_window U f h x).trans ?_, ?_, ?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hx (integral_nonneg fun _ => abs_nonneg _)
  · rw [norm_smul, Complex.norm_I, one_mul]
    refine (norm_energy_window U (hf.of_le (by simp)) hc hh x).trans ?_
    have hn : 0 ≤ ∫ s : ℝ, |deriv f s| := integral_nonneg fun _ => abs_nonneg _
    refine (mul_le_mul_of_nonneg_left hx (mul_nonneg (inv_pos.mpr hh).le hn)).trans_eq ?_
    rw [sub_eq_add_neg, Real.rpow_add hh, Real.rpow_neg_one]
    ring
  · rw [mul_assoc]
    exact (ht.modular_window hf hc hh hx hc₀).2

/-- A reading at each small positive width can use its own modular flow,
cutoffs and local vector. The comparison constants are uniform in h. -/
def WindowReading (S : Heat U) (f : ℝ → ℝ) (A c Δ R : ℝ) (r : ℝ → Reading E) : Prop :=
  ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ (M : ModularAction E) (P : Resolution M) (x : E),
    ‖x‖ ≤ A * h ^ (-Δ) ∧ ThermalTail P S f h x (A * h ^ (-Δ)) c ∧
    (r h).P time = Complex.I • energy U (window U f h x) ∧
    centered (r h).K (R * h) 0 = M.J (window U f h x)

variable {r : ℝ → Reading E} {R : ℝ}

theorem WindowReading.bounds (hw : WindowReading S f A c Δ R r)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hc₀ : 0 < c) :
    (∀ᶠ h : ℝ in 𝓝[>] 0, ‖(r h).P time‖ ≤
      ((∫ s : ℝ, |deriv f s|) * A) * h ^ (-1 - Δ)) ∧
    (∀ᶠ h : ℝ in 𝓝[>] 0, ‖centered (r h).K (R*h) 0‖ ≤
      (modularCost c f * A) * h ^ (-Δ)) := by
  rw [← Filter.eventually_and]
  filter_upwards [hw, self_mem_nhdsWithin] with h hp (hh : 0 < h)
  obtain ⟨M, P, x, hx, ht, he, hk⟩ := hp
  rw [he, hk]
  exact (power_window ht hf hc hh hx hc₀).2

theorem WindowReading.tendsto_origin (hw : WindowReading S f A c Δ R r)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hc₀ : 0 < c)
    (hΔ : Δ < 1) (hR : 0 < R) :
    Tendsto (fun h => (r h).origin (R*h)) (𝓝[>] 0) (𝓝 0) :=
  Reading.tendsto_origin hΔ hR (hw.bounds hf hc hc₀).1 (hw.bounds hf hc hc₀).2

end UniqueCFT.Diamond.Domain
end
