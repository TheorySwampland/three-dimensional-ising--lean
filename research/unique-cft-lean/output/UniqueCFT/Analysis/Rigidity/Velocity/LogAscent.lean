module

public import UniqueCFT.Analysis.Rigidity.Gradient
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Near a small positive value of an analytic cutoff, a power of
that cutoff rises more rapidly than a perturbation with logarithmic
derivative growth. The ascent stays in the original superlevel set. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.LogBound

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ G P : E → ℝ} {x : E} {α c B θ : ℝ}

private theorem ascent (hP : DifferentiableAt ℝ P x) (hG : DifferentiableAt ℝ G x)
    (hc : 0 < c) (hp : c ≤ ‖fderiv ℝ P x‖) (hg : 8*‖fderiv ℝ G x‖ < c) :
    ∃ᶠ y in 𝓝 x, P x < P y ∧ |G x| + P x < |G y| + P y := by
  have h := step_of_derivative hc (show c ≤ ‖-fderiv ℝ P x‖ by rwa [norm_neg])
    hP.hasFDerivAt.neg
  refine (h.and_eventually (hG.hasFDerivAt.isLittleO.bound
    (show 0 < c/16 by positivity))).mono ?_
  rintro y ⟨⟨hl,hm⟩,he⟩
  simp only [Pi.neg_apply,neg_lt_neg_iff,neg_sub_neg] at hl hm
  have hr := (norm_sub_norm_le (G x) (G y)).trans (norm_sub_rev _ _).le
  have ht := (norm_sub_norm_le (G y-G x) (fderiv ℝ G x (y-x))).trans he
  have ht' := (fderiv ℝ G x).le_opNorm (y-x)
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at hr
  rw [div_mul_eq_mul_div,le_div_iff₀' hc] at hm
  exact ⟨hl,by linarith only [hl,hm,hr,ht,ht',
    mul_le_mul_of_nonneg_right hg.le (norm_nonneg (y-x))]⟩

private theorem small (hc : 0 < c) (ha : 0 < α) (B : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 8*(B*(1+|Real.log t|)) < α*c*t^(-α) := by
  have h₁ : Tendsto (fun t : ℝ => t^α) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow ha.ne'] using
      (Real.continuousAt_rpow_const 0 α (.inr ha.le)).continuousWithinAt
        (s := Ioi 0) |>.tendsto
  have h₂ := (tendsto_log_mul_rpow_nhdsGT_zero ha).abs
  have ht : Tendsto (fun t : ℝ => (8*B)*(t^α+|Real.log t*t^α|)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [abs_zero,zero_add,mul_zero] using (h₁.add h₂).const_mul (8*B)
  filter_upwards [self_mem_nhdsWithin,ht.eventually_lt_const (mul_pos ha hc)] with t hp hl
  have hp' : 0 < t := hp
  rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos hp' α)] at hl
  rw [Real.rpow_neg hp'.le,← div_eq_mul_inv,lt_div_iff₀ (Real.rpow_pos_of_pos hp' α)]
  linarith only [hl]

theorem rise (hc : 0 < c) (hθ : θ < 1) (B : ℝ) :
    ∃ α > (0:ℝ), ∃ η > (0:ℝ), ∀ (ψ G : E → ℝ) (x : E),
      ψ x ∈ Ioc (0:ℝ) η → DifferentiableAt ℝ ψ x → DifferentiableAt ℝ G x →
      c*(ψ x)^θ ≤ ‖fderiv ℝ ψ x‖ →
      ‖fderiv ℝ G x‖ ≤ B*(1+|Real.log (ψ x)|) →
      ∃ᶠ y in 𝓝 x, ψ x < ψ y ∧ |G x| + (ψ x)^α < |G y| + (ψ y)^α := by
  let α := (1-θ)/2
  have ha : 0 < α := half_pos (sub_pos.mpr hθ)
  obtain ⟨η,hη,hs⟩ := (nhdsGT_basis_Ioc (0:ℝ)).eventually_iff.mp (small hc ha B)
  refine ⟨α,ha,η,hη,fun ψ G x hx hd hg hp hG => ?_⟩
  have hx' : 0 < ψ x := hx.1
  have hu := hd.hasFDerivAt.rpow_const (p := α) (Or.inl hx'.ne')
  have hb : α*c*(ψ x)^(-α) ≤ ‖fderiv ℝ (fun y => (ψ y)^α) x‖ := by
    rw [hu.fderiv,norm_smul,Real.norm_eq_abs,
      abs_of_pos (mul_pos ha (Real.rpow_pos_of_pos hx' _))]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hp
      (mul_nonneg ha.le (Real.rpow_nonneg hx'.le (α-1))))
    rw [show -α = α-1+θ by unfold α; ring,Real.rpow_add hx']
    ring
  have hh := ascent hu.differentiableAt hg
    (mul_pos (mul_pos ha hc) (Real.rpow_pos_of_pos hx' (-α))) hb
    ((mul_le_mul_of_nonneg_left hG (by norm_num : (0:ℝ) ≤ 8)).trans_lt (hs hx))
  exact (hh.and_eventually (hd.continuousAt.eventually (lt_mem_nhds hx'))).mono
    fun y hy => ⟨(Real.rpow_lt_rpow_iff hx'.le (le_of_lt hy.2) ha).mp hy.1.1,hy.1.2⟩

end UniqueCFT.Rigidity.Velocity.LogBound
end
