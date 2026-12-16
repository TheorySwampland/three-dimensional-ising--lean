module

public import UniqueCFT.Analysis.Rigidity.Chain.WeakPull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Reduction of the local estimate to a Euclidean space of the
same dimension. Translation uses the analytic germ at the new
zero and the original skew bound on a neighborhood of that zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def WeakPrinciple (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ {f : E → E} {G : E → E →L[ℝ] E →L[ℝ] ℝ},
    AnalyticAt ℝ f 0 → f 0 = 0 → ContDiffAt ℝ 1 G 0 →
    (∃ A : ℝ, ∀ᶠ x in 𝓝 (0:E), ∀ a b,
      |G x (fderiv ℝ f x a) b-G x (fderiv ℝ f x b) a| ≤ A*‖f x‖*‖a‖*‖b‖) →
    WeakLocal f (paired G f)

variable [FiniteDimensional ℝ E]

def hilbertChart (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] E :=
  (EuclideanSpace.equiv _ ℝ).trans (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.symm

theorem WeakPrinciple.from_euclidean
    (h : WeakPrinciple (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) : WeakPrinciple E := by
  intro f G hf hz hg hs
  let e := hilbertChart E
  exact WeakLocal.of_pull e (h (pullResidual_analytic e hf) (pullResidual_zero e hz)
    (pullField_contDiff e hg) (pull_skew e hf hs))

variable {G : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → E}

omit [FiniteDimensional ℝ E] in
private theorem translate_deriv {y x : E} (h : DifferentiableAt ℝ f (y+x)) :
    fderiv ℝ (fun z => f (y+z)) x = fderiv ℝ f (y+x) := by
  have hd : HasFDerivAt (fun z => y+z) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).const_add y
  exact (h.hasFDerivAt.comp x hd).fderiv

theorem WeakPrinciple.translated (h : WeakPrinciple E) (hf : AnalyticAt ℝ f 0)
    (hg : ContDiffAt ℝ 1 G 0)
    (hs : ∃ A : ℝ, ∀ᶠ x in 𝓝 (0:E), ∀ a b,
      |G x (fderiv ℝ f x a) b-G x (fderiv ℝ f x b) a| ≤ A*‖f x‖*‖a‖*‖b‖) :
    ∀ᶠ y in 𝓝 (0:E), f y = 0 →
      WeakLocal (fun x => f (y+x)) (fun x => paired G f (y+x)) := by
  obtain ⟨A,hA⟩ := hs
  filter_upwards [hf.eventually_analyticAt,hg.eventually (by simp),
    eventually_eventually_nhds.mpr hA] with y hy hgy hy'
  intro hz
  have ht : Tendsto (fun x : E => y+x) (𝓝 0) (𝓝 y) := by
    have hu : Continuous (fun x : E => y+x) := continuous_const.add continuous_id
    simpa only [add_zero] using hu.tendsto 0
  refine h (f := fun x => f (y+x)) (G := fun x => G (y+x)) ?_ (by rw [add_zero,hz]) ?_ ⟨A,?_⟩
  · exact hy.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero y)
  · exact (show ContDiffAt ℝ 1 G (y+0) by rwa [add_zero]).comp 0
      (show AnalyticAt ℝ (fun x : E => y+x) 0 from analyticAt_const.add analyticAt_id).contDiffAt
  filter_upwards [ht.eventually hy',ht.eventually hy.eventually_analyticAt] with x hx hx'
  rw [translate_deriv hx'.differentiableAt]
  exact hx

end UniqueCFT.Rigidity.Chain
end
