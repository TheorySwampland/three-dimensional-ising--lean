module

public import UniqueCFT.Analysis.Rigidity.AnalyticSupport
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On a least-dimensional analytic support, every analytic relation
holding on the prescribed set holds on a relatively open part of the
whole supporting plane. Along a line in the plane, differentiation
would decrease a finite order of vanishing to a contradiction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.AnalyticSupport

open Filter Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : Set E} {p : AnalyticSupport A} {u : E} {g : E → ℝ}

private theorem Least.no_order (hp : p.Least) (hu : u ∈ p.plane)
    (n : ℕ) (hg : AnalyticAt ℝ g 0) (hz : p.Vanishes g)
    {h : ℝ → ℝ} (ha : AnalyticAt ℝ h 0) (hn : h 0 ≠ 0)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), g (t • u) = t^n*h t) : False := by
  induction n generalizing g h with
  | zero =>
    have hw : g 0 = 0 := by
      unfold Vanishes at hz
      have hf := hz.self_of_nhds p.mem
      rwa [p.zero] at hf
    exact hn (by simpa only [hw,zero_smul,pow_zero,one_mul] using he.self_of_nhds.symm)
  | succ n ih =>
    let D := fun y => fderiv ℝ g y u
    let H := fun t : ℝ => ((n+1 : ℕ) : ℝ)*h t+t*deriv h t
    have hd : AnalyticAt ℝ D 0 := ((ContinuousLinearMap.apply ℝ ℝ u).analyticAt _).comp hg.fderiv
    have hh : AnalyticAt ℝ H 0 := (analyticAt_const.mul ha).add (analyticAt_id.mul ha.deriv)
    have h₀ : H 0 ≠ 0 := by
      simp only [H,zero_mul,add_zero]
      exact mul_ne_zero (by positivity) hn
    apply ih hd (hp.derivative hg hz hu) hh h₀
    have ht : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => t • u) := continuous_id.smul continuous_const
      simpa only [zero_smul] using hc.tendsto 0
    have he' : (fun t : ℝ => g (t • u)) =ᶠ[𝓝 0] (fun t => t^(n+1)*h t) := he
    filter_upwards [ht.eventually hg.eventually_analyticAt,ha.eventually_analyticAt,
      he'.deriv] with t ht' ha' heq
    have hl : HasDerivAt (fun s : ℝ => s • u) u t := by
      simpa only [one_smul,id_eq] using (hasDerivAt_id t).smul_const u
    have h₁ : HasDerivAt (fun s : ℝ => g (s • u)) (D (t • u)) t :=
      ht'.differentiableAt.hasFDerivAt.comp_hasDerivAt t hl
    have h₂ := (hasDerivAt_pow (n+1) t).mul ha'.differentiableAt.hasDerivAt
    refine (h₁.deriv.symm.trans heq).trans (h₂.deriv.trans ?_)
    simp only [H,Nat.add_sub_cancel,pow_succ]
    ring

theorem Least.line (hp : p.Least) (hu : u ∈ p.plane)
    (hg : AnalyticAt ℝ g 0) (hz : p.Vanishes g) :
    ∀ᶠ t in 𝓝 (0:ℝ), g (t • u) = 0 := by
  have hl : AnalyticAt ℝ (fun t : ℝ => g (t • u)) 0 := hg.comp_of_eq
    (analyticAt_id.smul analyticAt_const) (zero_smul _ _)
  by_contra h
  obtain ⟨n,w,hw,hn,he⟩ := hl.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr h
  exact hp.no_order hu n hg hz hw hn (by simpa only [sub_zero,smul_eq_mul] using he)

theorem Least.on_ball {r : ℝ} (hp : p.Least) (hr : 0 < r)
    (hg : AnalyticOnNhd ℝ g (ball (0:E) r)) (hz : p.Vanishes g)
    (hu : u ∈ p.plane) (hur : u ∈ ball (0:E) r) : g u = 0 := by
  have hl : AnalyticOnNhd ℝ (fun t : ℝ => g (t • u)) (Icc 0 1) := by
    intro t ht
    have ht' : t • u ∈ ball (0:E) r := by
      rw [mem_ball,dist_zero_right] at hur ⊢
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hur
    exact (hg _ ht').comp (f := fun s : ℝ => s • u) (x := t) (analyticAt_id.smul analyticAt_const)
  have h₀ := hp.line hu (hg _ (mem_ball_self hr)) hz
  have h := hl.eqOn_of_preconnected_of_eventuallyEq
    (g := fun _ => 0) analyticOnNhd_const isPreconnected_Icc
    (left_mem_Icc.mpr zero_le_one) h₀ (right_mem_Icc.mpr zero_le_one)
  simpa only [one_smul] using h

theorem Least.propagate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} (hp : p.Least) (hf : AnalyticAt ℝ f 0)
    (hz : ∀ᶠ x in 𝓝 p.point, x ∈ A → f (p.read x) = 0) :
    ∀ᶠ y in 𝓝 (0:E), y ∈ p.plane → f y = 0 := by
  obtain ⟨r,hr,ha⟩ := Metric.eventually_nhds_iff_ball.mp hf.eventually_analyticAt
  filter_upwards [ball_mem_nhds _ hr] with y hy hm
  apply norm_eq_zero.mp
  obtain ⟨L,_,hL⟩ := exists_dual_vector'' ℝ (f y)
  change L (f y) = ‖f y‖ at hL
  rw [← hL]
  refine hp.on_ball hr (g := L ∘ f) (fun z hz => (L.analyticAt _).comp (ha z hz)) ?_ hm hy
  unfold Vanishes
  filter_upwards [hz] with z hz' hm'
  rw [Function.comp_apply,hz' hm',map_zero]

end UniqueCFT.Rigidity.AnalyticSupport
end
