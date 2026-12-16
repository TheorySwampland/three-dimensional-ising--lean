module

public import UniqueCFT.Analysis.Rigidity.Ward.AnnulusSupport
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith

/-! Logarithmic differentiation of the cutoff annulus integral.
Compact control of the moving shell removes any regularity requirement
on the integrand at the origin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open MeasureTheory Set Metric Real Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ : Profile.Vector → ℝ} {g : Profile.Vector → E} {R L : ℝ}

namespace Annulus

def rate (χ : Profile.Vector → ℝ) (g : Profile.Vector → E) (s : ℝ) (z : Profile.Vector) :=
  fderiv ℝ χ (exp (-s) • z) (-(exp (-s) • z)) • g z

theorem pointwise (hχ : Profile.Cutoff χ R) (g : Profile.Vector → E) (s : ℝ)
    (z : Profile.Vector) : HasDerivAt (fun t : ℝ => (χ (exp (-t) • z) - χ z) • g z)
      (rate χ g s z) s := by
  have he : HasDerivAt (fun t : ℝ => exp (-t) • z) (-(exp (-s) • z)) s := by
    simpa only [mul_neg_one,neg_smul,Pi.neg_apply] using! ((hasDerivAt_id' s).neg.exp.smul_const z)
  have hf := (hχ.smooth.differentiable (by simp) (exp (-s) • z)).hasFDerivAt
  exact ((hf.comp_hasDerivAt s he).sub_const (χ z)).smul_const (g z)

theorem rate_continuous (hχ : Profile.Cutoff χ R) (hg : ContinuousOn g {z | z ≠ 0}) (L : ℝ) :
    ContinuousOn (fun p : ℝ × Profile.Vector => rate χ g p.1 p.2)
      (Icc (-L) L ×ˢ band R L) := by
  have hp : Continuous (fun p : ℝ × Profile.Vector => exp (-p.1) • p.2) := by fun_prop
  have hr := (hχ.smooth.continuous_fderiv_apply (by simp)).comp (hp.prodMk hp.neg)
  exact hr.continuousOn.smul ((continuous hg R L).comp continuous_snd.continuousOn
    (fun _ h => h.2))

theorem derivative (hχ : Profile.Cutoff χ R) (hg : ContinuousOn g {z | z ≠ 0})
    {s : ℝ} (hs : Icc (-L) L ∈ 𝓝 s) :
    Integrable (rate χ g s) ∧ HasDerivAt (annulus χ g) (∫ z, rate χ g s z) s := by
  have hc := rate_continuous hχ hg L
  have hv : ContinuousOn (rate χ g s) (band R L) :=
    hc.comp (continuous_const.prodMk continuous_id').continuousOn
      (fun _ hz => ⟨mem_of_mem_nhds hs,hz⟩)
  have hm := hv.integrableOn_compact (μ := volume) (compact _ _)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod (compact _ _)).exists_bound_of_continuousOn hc
  have hd : HasDerivAt (fun t : ℝ => ∫ z in band R L, (χ (exp (-t) • z) - χ z) • g z)
      (∫ z in band R L, rate χ g s z) s := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t z => (χ (exp (-t) • z) - χ z) • g z) (F' := rate χ g) (bound := fun _ => C)
      hs (.of_forall fun t => (integrable hχ hg L t).aestronglyMeasurable)
      (integrable hχ hg L s) hm.aestronglyMeasurable ?_
      (integrableOn_const (compact R L).measure_lt_top.ne) (.of_forall fun z t _ =>
        pointwise hχ g t z)).2
    filter_upwards [ae_restrict_mem (μ := volume) (compact R L).measurableSet] with z hz t ht
    exact hC (t,z) ⟨ht,hz⟩
  have hz (z : Profile.Vector) (hn : z ∉ band R L) : rate χ g s z = 0 := by
    refine (pointwise hχ g s z).unique ((hasDerivAt_const s (0:E)).congr_of_eventuallyEq ?_)
    filter_upwards [hs] with t ht
    rw [outside hχ ht z hn,sub_self,zero_smul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz] at hd
  exact ⟨hm.integrable_of_forall_notMem_eq_zero hz,hd.congr_of_eventuallyEq
    ((show ∀ᶠ t in 𝓝 s, t ∈ Icc (-L) L from hs).mono fun _ ht => (restrict hχ g ht).symm)⟩

end Annulus

theorem annulus_rate (hχ : Profile.Cutoff χ R) (hg : ContinuousOn g {z | z ≠ 0}) (s : ℝ) :
    Integrable (Annulus.rate χ g s) ∧
      HasDerivAt (annulus χ g) (∫ z, Annulus.rate χ g s z) s :=
  Annulus.derivative hχ hg (L := |s|+1)
    (Icc_mem_nhds (by linarith only [neg_abs_le s]) (by linarith only [le_abs_self s]))

theorem annulus_derivative (hχ : Profile.Cutoff χ R) (hg : ContinuousOn g {z | z ≠ 0}) :
    HasDerivAt (annulus χ g) (∫ z, fderiv ℝ χ z (-z) • g z) 0 := by
  simpa only [Annulus.rate,neg_zero,exp_zero,one_smul] using (annulus_rate hχ hg 0).2

end UniqueCFT.Rigidity.Ward
end
