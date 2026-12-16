module

public import UniqueCFT.Analysis.Normal.SmallTrace
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! All fixed iterated real derivatives are determined by exponentially
accurate values provided both families have holomorphic extensions
bounded on each exponentially shrinking complex ball. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.NormalFamily

open Filter Set Metric
open scoped Topology Classical

variable {X E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {L : X →L[ℝ] E} {x : X} {f g : ℕ → X → ℝ}

omit [IsScalarTower ℝ ℂ E] in
theorem Traced.sub (hf : Traced L x f) (hg : Traced L x g) :
    Traced L x (fun j => f j - g j) := by
  intro r hr hr'
  obtain ⟨s,hs,hs'⟩ := exists_between hr'
  have hp := hr.trans hs
  filter_upwards [hf s hp hs',hg s hp hs',compare_exp hr.le hs 2] with j hj hk he
  obtain ⟨F,hF⟩ := hj
  obtain ⟨G,hG⟩ := hk
  have h : Trace L x (f j-g j) (F-G) (s^j) ((s^j)⁻¹ + (s^j)⁻¹) := by
    refine ⟨fun z hz => (hF.analytic z hz).sub (hG.analytic z hz),
      fun z hz => (norm_sub_le _ _).trans (add_le_add (hF.bound z hz) (hG.bound z hz)),?_⟩
    intro y hy
    simp only [Pi.sub_apply,Complex.sub_re,hF.value _ hy,hG.value _ hy]
  refine ⟨_,h.mono (pow_le_pow_left₀ hr.le hs.le _) ?_⟩
  have hrj := pow_pos hr j
  have hsj := pow_pos hp j
  field_simp
  linarith only [he]

theorem Traced.regular (hf : Traced L x f) : ∀ᶠ j in atTop, AnalyticAt ℝ (f j) x := by
  filter_upwards [hf (1/2) (by norm_num) (by norm_num)] with j hj
  obtain ⟨F,hF⟩ := hj
  have hr : 0 < (1/2:ℝ)^j := by positivity
  have ha : AnalyticAt ℝ F (L x) := (hF.analytic _ (mem_ball_self hr)).restrictScalars
  exact ((Complex.reCLM.analyticAt _).comp (ha.comp (L.analyticAt x))).congr
    (Eventually.mono (ball_mem_nhds x hr) fun y hy => hF.value y hy)

omit [NormedSpace ℝ X] in
theorem SmallTrace.limit (hs : SmallTrace x f) :
    Tendsto (fun j => f j x) atTop (𝓝 0) := by
  obtain ⟨τ,hτ,hτ',h⟩ := hs
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one hτ.le hτ')
  filter_upwards [h (1/2) (by norm_num) (by norm_num)] with j hj
  rw [Real.norm_eq_abs]
  exact hj _ (mem_ball_self (by positivity))

theorem SmallTrace.jet (hi : ∀ z, ‖L z‖ = ‖z‖)
    (hf : Traced L x f) (hs : SmallTrace x f) (n : ℕ) (v : Fin n → X) :
    Tendsto (fun j => iteratedFDeriv ℝ n (f j) x v) atTop (𝓝 0) := by
  induction n generalizing f with
  | zero => simpa only [iteratedFDeriv_zero_apply] using hs.limit
  | succ n ih =>
    let u := v (Fin.last n)
    have ht := ih (hf.derivative hi u) (hs.derivative hf hi u) (Fin.init v)
    refine ht.congr' ?_
    filter_upwards [hf.regular] with j hj
    let A := ContinuousLinearMap.apply ℝ ℝ u
    change iteratedFDeriv ℝ n (A ∘ fderiv ℝ (f j)) x (Fin.init v) = _
    rw [A.iteratedFDeriv_comp_left (hj.fderiv.contDiffAt (n := n)) le_rfl,
      iteratedFDeriv_succ_apply_right]
    rfl

theorem SmallTrace.jet_difference (hi : ∀ z, ‖L z‖ = ‖z‖)
    (hf : Traced L x f) (hg : Traced L x g)
    (hs : SmallTrace x (fun j => f j-g j)) (n : ℕ) (v : Fin n → X) :
    Tendsto (fun j => iteratedFDeriv ℝ n (f j) x v - iteratedFDeriv ℝ n (g j) x v)
      atTop (𝓝 0) := by
  refine (hs.jet hi (hf.sub hg) n v).congr' ?_
  filter_upwards [hf.regular,hg.regular] with j h₁ h₂
  rw [iteratedFDeriv_sub_apply h₁.contDiffAt h₂.contDiffAt]
  rfl

end UniqueCFT.NormalFamily
end
