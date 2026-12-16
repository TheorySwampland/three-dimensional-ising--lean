module

public import UniqueCFT.Analysis.Rigidity.RealPreparation.Formal
public import UniqueCFT.Analysis.Rigidity.RealPreparation.Reading
public import UniqueCFT.Analysis.Rigidity.Approx.TaylorEval
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Analysis.Analytic.Constructions

/-! Real preparation in a coordinate system whose last variable
is indexed by none. Taking the real part after multiplication by
the inverse unit preserves the constant leading coefficient. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.RealPreparation

open MvPowerSeries Approx Filter
open scoped Topology Classical

variable {σ : Type} [Fintype σ]

def axisLine (σ : Type) (t : ℝ) (i : Option σ) := i.elim t fun _ => 0

omit [Fintype σ] in
theorem axisLine_tendsto :
    Tendsto (axisLine σ) (𝓝 (0:ℝ)) (𝓝 0) := by
  rw [tendsto_pi_nhds]
  rintro (_|i)
  · exact tendsto_id
  exact tendsto_const_nhds

theorem real_identity {d : ℕ} {f t : ℝ} {u : ℂ} {p : Fin d → ℂ}
    (hu : u ≠ 0) (hv : (u⁻¹).re ≠ 0)
    (h : (f:ℂ) = u * ((t:ℂ)^d + ∑ j : Fin d, p j * (t:ℂ)^j.val)) :
    f = ((u⁻¹).re)⁻¹ * (t^d + ∑ j : Fin d, (p j).re * t^j.val) := by
  have he := congrArg (fun z : ℂ => (u⁻¹ * z).re) h
  simp only [inv_mul_cancel_left₀ hu,← Complex.ofReal_pow,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.add_re,Complex.re_sum] at he
  rw [← he,inv_mul_cancel_left₀ hv]

theorem coordinate {f : (Option σ → ℝ) → ℝ} (hf : AnalyticAt ℝ f 0)
    (hne : ¬∀ᶠ t in 𝓝 (0:ℝ), f (axisLine σ t) = 0) :
    ∃ n : ℕ, ∃ c : Fin n → (σ → ℝ) → ℝ, ∃ u : (Option σ → ℝ) → ℝ,
      (∀ j, AnalyticAt ℝ (c j) 0) ∧ (∀ j, c j 0 = 0) ∧
      AnalyticAt ℝ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ x in 𝓝 (0 : Option σ → ℝ),
        f x = u x * (x none ^ n + ∑ j : Fin n, c j (x ∘ some) * x none ^ j.val) := by
  let F := MvPowerSeries.map (algebraMap ℝ ℂ) (taylor (series f))
  have hc : Conv F := conv_taylor hf
  have he : ∀ᶠ x in 𝓝 (0:Option σ → ℝ), eval F x = (f x : ℂ) := eval_taylor hf
  have hn : ∃ j, coeff (Finsupp.single none j) F ≠ 0 := by
    by_contra! hz
    apply hne
    filter_upwards [axisLine_tendsto.eventually he] with t ht
    apply Complex.ofReal_eq_zero.mp
    exact ht.symm.trans (axis_vanish hz _ fun _ => rfl)
  obtain ⟨n,p,u,hu,hu₀,hur,hf',hp,hd,hp',hp₀⟩ := prepare_series hc
    (fun j => real_taylor (series f) _) hn
  have hU : eval u 0 ≠ 0 := by rwa [eval_zero]
  let v (x : Option σ → ℝ) := ((eval u x)⁻¹).re
  have hv : AnalyticAt ℝ v 0 := (Complex.reCLM.analyticAt _).comp (hu.analytic.inv hU)
  have hv₀ : v 0 ≠ 0 := inverse_real hU (by rwa [eval_zero])
  refine ⟨n,fun j x => (eval (p.coeff j.val) x).re,fun x => (v x)⁻¹,?_,?_,
    hv.inv hv₀,inv_ne_zero hv₀,?_⟩
  · exact fun j => (Complex.reCLM.analyticAt _).comp (hp' j.val).analytic
  · intro j
    simp only [eval_zero,hp₀ _ j.isLt,Complex.zero_re]
  filter_upwards [he,hu.eval_mul (Conv.fromPoly hp'),eval_polynomial hp' hp hd,
    hu.analytic.continuousAt.eventually_ne hU,hv.continuousAt.eventually_ne hv₀]
    with x hx hx' hx'' hu' hv'
  refine real_identity (p := fun j => eval (p.coeff j.val) (x ∘ some)) hu' hv' ?_
  rw [← hx,hf',hx',Pi.mul_apply,hx'']

end UniqueCFT.Rigidity.RealPreparation
end
