module

public import UniqueCFT.Analysis.Rigidity.AnalyticAverage
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.FunProp

/-! Analytic division by a single coordinate, with parameters.
The value on the slice of the quotient is the partial derivative.
The construction is uniform and does not require division away
from the slice followed by a removable-singularities theorem. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Hadamard

open MeasureTheory Filter Set Metric
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E × ℝ → F} {a : E}

def scale (t : ℝ) : E × ℝ →L[ℝ] E × ℝ :=
  (ContinuousLinearMap.fst ℝ E ℝ).prod (t • ContinuousLinearMap.snd ℝ E ℝ)

theorem scale_apply (t : ℝ) (x : E × ℝ) : scale t x = (x.1,t*x.2) := rfl

theorem scale_continuous : Continuous (scale (E := E)) := by
  have he : scale (E := E) = fun t => scale 0 + t • (scale 1 - scale 0) := by
    funext t
    ext x <;> simp [scale_apply]
  rw [he]
  fun_prop

theorem scale_norm {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ‖scale (E := E) t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro x
  rw [one_mul,scale_apply,Prod.norm_mk,norm_mul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact max_le (norm_fst_le x)
    ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (norm_snd_le x))

def normal (f : E × ℝ → F) (x : E × ℝ) := fderiv ℝ f x (0,1)

def quotient (f : E × ℝ → F) (x : E × ℝ) :=
  ∫ t in (0:ℝ)..1, normal f (scale t x)

theorem analytic_normal {x : E × ℝ} (hf : AnalyticAt ℝ f x) : AnalyticAt ℝ (normal f) x :=
  ((ContinuousLinearMap.apply ℝ F ((0:E),(1:ℝ))).analyticAt _).comp hf.fderiv

theorem analytic_quotient (hf : AnalyticAt ℝ f (a,0)) :
    AnalyticAt ℝ (quotient f) (a,0) := by
  let x₀ : E × ℝ := (a,0)
  have hh : AnalyticAt ℝ (fun z => normal f (x₀+z)) 0 :=
    (analytic_normal hf).comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero x₀)
  have ha := analytic_average hh scale_continuous (fun _ h => scale_norm h)
  have he : quotient f = (fun z => ∫ t in (0:ℝ)..1, normal f (x₀+scale t z)) ∘
      (fun z => z-x₀) := by
    funext z
    have h₀ (t : ℝ) : scale t x₀ = x₀ := by simp [x₀,scale_apply]
    simp only [quotient,Function.comp_apply,map_sub,h₀,add_sub_cancel]
  rw [he]
  exact ha.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self x₀)

theorem quotient_zero (f : E × ℝ → F) (a : E) : quotient f (a,0) = normal f (a,0) := by
  simp [quotient,scale_apply]

theorem expand (hf : AnalyticAt ℝ f (a,0)) :
    ∀ᶠ x in 𝓝 (a,(0:ℝ)), f x = f (x.1,0) + x.2 • quotient f x := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp hf.eventually_analyticAt
  filter_upwards [ball_mem_nhds (a,(0:ℝ)) hr] with x hx
  have hs (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : AnalyticAt ℝ f (scale t x) := by
    rw [uIcc_of_le zero_le_one] at ht
    apply h
    have he : scale t (a,(0:ℝ)) = (a,0) := by simp [scale_apply]
    rw [mem_ball,dist_eq_norm] at hx ⊢
    rw [← he,← map_sub]
    have hbound := (scale (E := E) t).le_of_opNorm_le (scale_norm (E := E) ht) (x-(a,0))
    rw [one_mul] at hbound
    exact hbound.trans_lt hx
  have hc : Continuous (fun t => scale t x) := (scale_continuous (E := E)).clm_apply continuous_const
  have hn : ContinuousOn (fun t => x.2 • normal f (scale t x)) (uIcc (0:ℝ) 1) :=
    fun t ht => (continuousAt_const.smul ((analytic_normal (hs t ht)).continuousAt.comp
      (f := fun s => scale s x) (hc.continuousAt (x := t)))).continuousWithinAt
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun s => f (scale s x)) (x.2 • normal f (scale t x)) t := by
    have hl : HasDerivAt (fun s => scale s x) (x.2 • ((0:E),(1:ℝ))) t := by
      simpa only [scale_apply,Prod.smul_mk,smul_zero,smul_eq_mul,mul_one,one_mul,id_eq] using!
        (hasDerivAt_const t x.1).prodMk ((hasDerivAt_id t).mul_const x.2)
    have he := (hs t ht).differentiableAt.hasFDerivAt.comp_hasDerivAt
      (f := fun s => scale s x) t hl
    rw [map_smul] at he
    exact he
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hn.intervalIntegrable
  rw [intervalIntegral.integral_smul,scale_apply 1,one_mul,Prod.mk.eta,scale_apply 0,zero_mul] at he
  exact (sub_eq_iff_eq_add'.mp he.symm)

end UniqueCFT.Rigidity.Hadamard
end
