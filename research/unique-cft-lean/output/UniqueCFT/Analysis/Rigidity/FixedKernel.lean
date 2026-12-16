module

public import UniqueCFT.Analysis.Rigidity.Jacobian
public import UniqueCFT.Analysis.Rigidity.KernelTwo
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Abel

/-! The kernel of the linearized reduced equation is precisely the
space of fixed perturbations of the original operator at the lifted
point. In particular its dimension can be tested in the original
coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E → E} {q : E}

abbrev FixedKernel (T : E → E) (p : E) :=
  (fderiv ℝ T p - ContinuousLinearMap.id ℝ E).ker

namespace Germ

variable (M : Germ T q)

theorem change_on_fixed {p : E} (hf : DifferentiableAt ℝ T p)
    (v : FixedKernel T p) : fderiv ℝ M.change p v = M.project v := by
  have ht : fderiv ℝ T p v = v := sub_eq_zero.mp v.property
  have h₁ := hf.hasFDerivAt.sub (hasFDerivAt_id (𝕜 := ℝ) p)
  have h₂ := M.split.center.hasFDerivAt.comp p h₁
  have h₃ := M.split.center.hasFDerivAt.comp p
    ((hasFDerivAt_id (𝕜 := ℝ) p).sub_const q)
  have h₄ : fderiv ℝ M.change p =
      M.split.center.comp (ContinuousLinearMap.id ℝ E) -
      ((fderiv ℝ T p - ContinuousLinearMap.id ℝ E) -
        M.split.center.comp (fderiv ℝ T p - ContinuousLinearMap.id ℝ E)) :=
    (h₃.sub (h₁.sub h₂)).fderiv
  rw [h₄]
  simp only [sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    ht,sub_self,map_zero,sub_zero]
  rfl

variable [CompleteSpace E]

theorem change_lift (hT : AnalyticAt ℝ T q) :
    ∀ᶠ x in 𝓝 (0:M.Base), ∀ u : M.Base,
      fderiv ℝ M.change (M.lift x) (fderiv ℝ M.lift x u) = u := by
  have ht : Tendsto M.Base.subtypeL (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using M.Base.subtypeL.continuous.tendsto 0
  have he : M.change ∘ M.lift =ᶠ[𝓝 (0:M.Base)] M.Base.subtypeL :=
    ht.eventually M.change_chart
  filter_upwards [he.fderiv (𝕜 := ℝ),
    M.lift_limit.eventually (M.analytic_change hT).eventually_analyticAt,
    (M.analytic_lift hT).eventually_analyticAt] with x hx hc hl u
  rw [fderiv_comp x hc.differentiableAt hl.differentiableAt,
    M.Base.subtypeL.hasFDerivAt.fderiv] at hx
  exact congrArg (fun L : M.Base →L[ℝ] E => L u) hx

theorem kernel_equiv (hT : AnalyticAt ℝ T q) :
    ∀ᶠ x in 𝓝 (0:M.Base),
      Nonempty ((fderiv ℝ M.drift x).ker ≃ₗ[ℝ] FixedKernel T (M.lift x)) := by
  have hi : (fderiv ℝ M.change q).IsInvertible :=
    ⟨M.linear,M.change_derivative.hasFDerivAt.fderiv.symm⟩
  have hh := (M.analytic_change hT).fderiv.continuousAt.eventually hi.eventually_nhds
  filter_upwards [M.jacobian hT,M.change_lift hT,M.lift_limit.eventually hh,
    M.lift_limit.eventually hT.eventually_analyticAt] with x hj hp hI ht
  let V := (fderiv ℝ M.drift x).ker
  let J := fderiv ℝ M.lift x
  have hk (u : V) : J u ∈ FixedKernel T (M.lift x) := by
    change fderiv ℝ T (M.lift x) (J u) - J u = 0
    exact (hj _).trans (congrArg Subtype.val (show fderiv ℝ M.drift x u = 0 from u.property))
  let i := (J.domRestrict V).codRestrict (FixedKernel T (M.lift x)) hk
  refine ⟨LinearEquiv.ofBijective i.toLinearMap ⟨?_,?_⟩⟩
  · intro u v h
    have he : J u = J v := congrArg Subtype.val h
    apply Subtype.ext
    apply Subtype.ext
    exact (hp u).symm.trans ((congrArg (fderiv ℝ M.change (M.lift x)) he).trans (hp v))
  intro v
  obtain ⟨L,hL⟩ := hI
  have hw : J (M.project v) = v := by
    apply L.injective
    change (L : E →L[ℝ] E) (J (M.project v)) = (L : E →L[ℝ] E) v
    rw [hL]
    exact (hp _).trans (M.change_on_fixed ht.differentiableAt v).symm
  have hs : M.project v ∈ V := by
    change fderiv ℝ M.drift x (M.project v) = 0
    apply Subtype.ext
    rw [← hj,show fderiv ℝ M.lift x (M.project v) = v.val from hw]
    exact v.property
  exact ⟨⟨M.project v,hs⟩,Subtype.ext hw⟩

theorem kernel_drift (hT : AnalyticAt ℝ T q) :
    ∀ᶠ x in 𝓝 (0:M.Base),
      Module.finrank ℝ (fderiv ℝ M.drift x).ker =
        Module.finrank ℝ (FixedKernel T (M.lift x)) :=
  (M.kernel_equiv hT).mono fun _ ⟨e⟩ => e.finrank_eq

end Germ
end UniqueCFT.Rigidity
end
