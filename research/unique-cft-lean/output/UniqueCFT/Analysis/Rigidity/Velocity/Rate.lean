module

public import UniqueCFT.Analysis.Rigidity.Velocity.Arc
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The same Euler velocity works for any finite list of analytic
observables. The relative speeds come from their integer orders and
may differ when two points approach one another to high order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Filter Set
open scoped Topology

theorem relative_rate {u : ℝ → ℝ} (ha : AnalyticAt ℝ u 0) (hz : u 0 = 0) :
    ∃ C ≥ (1:ℝ), ∀ᶠ t in 𝓝 (0:ℝ), ∃ k ∈ Icc (1:ℝ) C, (-2*t)*deriv u t = -k*u t := by
  obtain ⟨n,hn,hh⟩ := radial_order ha hz
  have hc : 1 ≤ 2*n+1 := by linarith only [hn]
  refine ⟨2*n+1,hc,?_⟩
  filter_upwards [hh] with t ht
  rw [smul_eq_mul,smul_eq_mul,Real.norm_eq_abs,Real.norm_eq_abs] at ht
  by_cases he : u t = 0
  · rw [he,mul_zero,sub_zero,abs_zero,zero_div] at ht
    refine ⟨1,⟨le_rfl,hc⟩,?_⟩
    rw [he,mul_zero,mul_assoc,abs_nonpos_iff.mp ht,mul_zero]
  let k := 2*(t*deriv u t)/u t
  have hk : |k-2*n| ≤ 1 := by
    unfold k
    rw [div_sub' he,abs_div,div_le_one (abs_pos.mpr he)]
    rw [show 2*(t*deriv u t)-u t*(2*n) = 2*(t*deriv u t-n*u t) by ring,
      abs_mul,abs_of_pos two_pos]
    linarith only [ht]
  refine ⟨k,⟨?_,?_⟩,?_⟩
  · linarith only [hn,(abs_le.mp hk).1]
  · linarith only [(abs_le.mp hk).2]
  unfold k
  rw [neg_mul (2*(t*deriv u t)/u t),div_mul_cancel₀ _ he]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {γ : ℝ → E}

theorem arc_rate (hγ : AnalyticAt ℝ γ 0) (h₀ : γ 0 = 0)
    (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) :
    ∃ C ≥ (1:ℝ), ∀ᶠ t in 𝓝 (0:ℝ), ∃ k ∈ Icc (1:ℝ) C,
      fderiv ℝ f (γ t) ((-2*t) • deriv γ t) = -k*f (γ t) := by
  have ht : Tendsto γ (𝓝 0) (𝓝 0) := h₀ ▸ hγ.continuousAt.tendsto
  obtain ⟨C,hC,he⟩ := relative_rate (hf.comp_of_eq hγ h₀)
    (by rw [Function.comp_apply,h₀,hz])
  refine ⟨C,hC,?_⟩
  filter_upwards [he,hγ.eventually_analyticAt,ht.eventually hf.eventually_analyticAt]
    with t he h₁ h₂
  obtain ⟨k,hk,hd⟩ := he
  have hi := h₂.differentiableAt.hasFDerivAt.comp_hasDerivAt t h₁.differentiableAt.hasDerivAt
  refine ⟨k,hk,?_⟩
  rw [map_smul,smul_eq_mul,← hi.deriv]
  exact hd

end UniqueCFT.Rigidity.Velocity
end
