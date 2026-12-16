module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The negative Euler derivative along an analytic arc contracts
both its radius and every nonnegative analytic observable vanishing at
the center. The speed bound may depend on the order of the arc. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {γ : ℝ → E}

theorem radial_order (ha : AnalyticAt ℝ γ 0) (hz : γ 0 = 0) :
    ∃ n : ℝ, 1 ≤ n ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ‖t • deriv γ t - n • γ t‖ ≤ ‖γ t‖/2 := by
  by_cases hh : ∀ᶠ t in 𝓝 (0:ℝ), γ t = 0
  · have he : γ =ᶠ[𝓝 0] fun _ => 0 := hh
    refine ⟨1,le_rfl,?_⟩
    filter_upwards [he,he.deriv] with t ht hd
    simp only [ht,hd,deriv_const,smul_zero,sub_zero,norm_zero,zero_div,le_refl]
  obtain ⟨n,g,hg,hg₀,he⟩ := ha.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hh
  have hn : n ≠ 0 := by
    intro h
    have hi := he.self_of_nhds
    rw [hz,h,pow_zero,one_smul] at hi
    exact hg₀ hi.symm
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine ⟨↑(m+1 : ℕ),by exact_mod_cast Nat.succ_pos m,?_⟩
  have hh : γ =ᶠ[𝓝 0] (fun t : ℝ => t^(m+1)) • g := by
    simpa only [EventuallyEq,Pi.smul_apply',sub_zero] using he
  have hc : ContinuousAt (fun t : ℝ => ‖t • deriv g t‖) 0 :=
    (continuousAt_id.smul hg.deriv.continuousAt).norm
  have hv : ∀ᶠ t in 𝓝 (0:ℝ), ‖t • deriv g t‖ < ‖g t‖/2 :=
    hc.eventually_lt (hg.continuousAt.norm.div_const 2)
      (by simpa only [zero_smul,norm_zero] using half_pos (norm_pos_iff.mpr hg₀))
  filter_upwards [hh,hh.deriv,hg.eventually_analyticAt,hv] with t ht hd hu hb
  have hq := (hasDerivAt_pow (m+1) t).smul hu.differentiableAt.hasDerivAt
  change γ t = t^(m+1) • g t at ht
  rw [ht,hd,hq.deriv,Nat.add_sub_cancel,smul_add,smul_smul t,
    smul_smul t,smul_smul (↑(m+1:ℕ) : ℝ),show t*((↑(m+1:ℕ) : ℝ)*t^m) =
      (↑(m+1:ℕ) : ℝ)*t^(m+1) by ring,add_sub_cancel_right,mul_comm t,← smul_smul,
      norm_smul,norm_smul (t^(m+1)),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hb.le (norm_nonneg _)

theorem arc_speed (ha : AnalyticAt ℝ γ 0) (hz : γ 0 = 0) :
    ∃ C > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ), ‖(-t) • deriv γ t‖ ≤ C*‖γ t‖ := by
  obtain ⟨n,hn,hh⟩ := radial_order ha hz
  refine ⟨n+1,by linarith only [hn],?_⟩
  filter_upwards [hh] with t ht
  have he := norm_sub_norm_le (t • deriv γ t) (n • γ t)
  rw [norm_smul_of_nonneg (zero_le_one.trans hn)] at he
  rw [neg_smul,norm_neg]
  linarith only [he,ht,norm_nonneg (γ t)]

theorem arc_scalar {u : ℝ → ℝ} (ha : AnalyticAt ℝ u 0) (hz : u 0 = 0)
    (hp : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ u t) :
    ∀ᶠ t in 𝓝 (0:ℝ), -t * deriv u t ≤ -(u t)/2 := by
  obtain ⟨n,hn,hh⟩ := radial_order ha hz
  filter_upwards [hh,hp] with t ht he
  rw [smul_eq_mul,smul_eq_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg he] at ht
  linarith only [(abs_le.mp ht).1,le_mul_of_one_le_left he hn]

end UniqueCFT.Rigidity.Velocity
end
