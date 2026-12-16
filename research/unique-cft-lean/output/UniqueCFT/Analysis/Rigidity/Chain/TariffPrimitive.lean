module

public import UniqueCFT.Analysis.Rigidity.Chain.Tariff
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A free-end bound gives the weak primitive with exactly the
chosen coefficient. The end payments disappear at zeros and the
higher power of the edge length gives a modulus tending to zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain.Tariff

open Set Filter Finset
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {v : E → ℝ} {ω : Form E} {β ε : ℝ}

theorem primitive (hs : IsCompact S) (hv : ContinuousOn v S) (hn : ∀ x ∈ S, 0 ≤ v x)
    (hz : 0 ∈ S) (hv₀ : v 0 = 0) (hb : 0 < β) (he : 0 ≤ ε)
    (h : ∀ (n : ℕ) (p : ℕ → E), (∀ i ≤ n, p i ∈ S) → profit β ε v ω p n ≤ 0) :
    ∃ H : E → ℝ, WeakPrimitive S v ω H ε := by
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn hv
  have hβ : 0 < β/4 := by positivity
  let σ := fun d : ℝ => (2*B)^(β/4) * d^(β/4)
  have ht : Tendsto σ (𝓝 0) (𝓝 0) := by
    have hc : Continuous σ := continuous_const.mul (continuous_id'.rpow_const
      (fun _ => Or.inr hβ.le))
    simpa only [σ,Real.zero_rpow hβ.ne',mul_zero] using hc.tendsto 0
  have hfee (x y : E) (hx : x ∈ S) (hy : y ∈ S) :
      fee β ε v x y ≤ ε * radiusCost v σ x y := by
    have hu : v x + v y ≤ 2*B := by
      linarith only [(le_abs_self _).trans (hB x hx),(le_abs_self _).trans (hB y hy)]
    rw [fee,radiusCost,← mul_assoc ε]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) he)
      (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (add_nonneg (hn _ hx) (hn _ hy)) hu hβ.le)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hc (x : E) (hx : v x = 0) : cap β v x = 0 := by
    rw [cap,hx,Real.zero_rpow (show 1+β ≠ 0 by positivity)]
  have hr : RadiusBound S v ω ε σ := by
    intro n p hp h₀ h₁
    have hh := h n p hp
    rw [profit,hc _ h₀,hc _ h₁,sub_zero,sub_zero,sub_nonpos] at hh
    rw [mul_sum]
    exact hh.trans (sum_le_sum fun i hi =>
      hfee _ _ (hp _ (mem_range.mp hi).le) (hp _ (mem_range.mp hi)))
  exact hr.primitive he hz hv₀ ht

end UniqueCFT.Rigidity.Chain.Tariff
end
