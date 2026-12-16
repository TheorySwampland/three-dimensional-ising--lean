module

public import UniqueCFT.Analysis.Harmonic
public import UniqueCFT.Field.AnalyticGeometry
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Uniqueness

/-! Analytic continuation of harmonicity in one field insertion.
Only the four-point kernel and its derivatives on the separated locus enter.
The other three variables may move throughout the continuation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation Filter
open scoped Topology ContDiff

private def firstLift : Point 2 →L[ℝ] Config 2 4 :=
  ContinuousLinearMap.single ℝ (fun _ : Fin 4 => Point 2) 0

private def insertFirst (x : Config 2 4) (z : Point 2) : Config 2 4 :=
  ![z, x 1, x 2, x 3]

private theorem insertFirst_self (x : Config 2 4) : insertFirst x (x 0) = x := by
  funext i
  fin_cases i <;> rfl

private theorem hasFDerivAt_insertFirst (x : Config 2 4) (z : Point 2) :
    HasFDerivAt (insertFirst x) firstLift z := by
  have he : insertFirst x = fun y => firstLift y + insertFirst x 0 := by
    funext y i
    fin_cases i <;> simp [insertFirst, firstLift]
  rw [he]
  exact firstLift.hasFDerivAt.add_const _

/-- The first insertion moves affinely while the other three are fixed. -/
theorem analyticAt_insert_first {F : Config 2 4 → ℝ} {x : Config 2 4}
    (hf : AnalyticAt ℝ F x) :
    AnalyticAt ℝ (fun u => F ![u, x 1, x 2, x 3]) (x 0) := by
  have ha : AnalyticAt ℝ (insertFirst x) (x 0) := by
    apply AnalyticAt.pi
    intro i
    fin_cases i <;> simp [insertFirst] <;> first | exact analyticAt_id | exact analyticAt_const
  have hh : AnalyticAt ℝ F (insertFirst x (x 0)) := by rwa [insertFirst_self]
  exact hh.comp ha

private def dirDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (v : E) (u : E) : ℝ :=
  fderiv ℝ f u v

private theorem analyticAt_dirDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E → ℝ} {x : E} (h : AnalyticAt ℝ F x) (v : E) :
    AnalyticAt ℝ (dirDeriv F v) x := by
  let ev := ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)
  exact (ev.analyticAt_bilinear _).comp₂ h.fderiv (analyticAt_const (v := v))

private theorem dirDeriv_insert {F : Config 2 4 → ℝ} {x : Config 2 4}
    {z : Point 2} (h : AnalyticAt ℝ F (insertFirst x z)) (v : Point 2) :
    dirDeriv (F ∘ insertFirst x) v z = dirDeriv F (firstLift v) (insertFirst x z) := by
  exact DFunLike.congr_fun ((h.differentiableAt.hasFDerivAt.comp z
    (hasFDerivAt_insertFirst x z)).fderiv) v

private theorem laplacian3_insert {F : Config 2 4 → ℝ} {x : Config 2 4}
    (hf : AnalyticAt ℝ F x) :
    laplacian3 (F ∘ insertFirst x) (x 0) =
      ∑ i : Fin 3, dirDeriv (dirDeriv F (firstLift (Pi.single i 1)))
        (firstLift (Pi.single i 1)) x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  let v : Point 2 := Pi.single i 1
  have h₀ : AnalyticAt ℝ F (insertFirst x (x 0)) := by rwa [insertFirst_self]
  have hc := (hasFDerivAt_insertFirst x (x 0)).continuousAt
  have he : dirDeriv (F ∘ insertFirst x) v =ᶠ[𝓝 (x 0)]
      dirDeriv F (firstLift v) ∘ insertFirst x :=
    (hc.eventually h₀.eventually_analyticAt).mono fun _ hu => dirDeriv_insert hu v
  change fderiv ℝ (dirDeriv (F ∘ insertFirst x) v) (x 0) v = _
  rw [he.fderiv_eq]
  exact (dirDeriv_insert (analyticAt_dirDeriv h₀ (firstLift v)) v).trans
    (congrArg _ (insertFirst_self x))

/-- The first-variable Laplacian of an analytic four-point kernel is
analytic in all four insertion points. -/
theorem analyticOnNhd_laplacian3_first {F : Config 2 4 → ℝ}
    (hf : AnalyticOnNhd ℝ F {x | Function.Injective x}) :
    AnalyticOnNhd ℝ
      (fun x : Config 2 4 => laplacian3 (fun u => F ![u, x 1, x 2, x 3]) (x 0))
      {x | Function.Injective x} := by
  intro x hx
  have h := hf x hx
  apply AnalyticAt.congr _ ((h.eventually_analyticAt.mono fun z hz => (laplacian3_insert hz).symm) :
    (fun z : Config 2 4 => ∑ i : Fin 3, dirDeriv (dirDeriv F (firstLift (Pi.single i 1)))
      (firstLift (Pi.single i 1)) z) =ᶠ[𝓝 x]
    (fun z => laplacian3 (F ∘ insertFirst z) (z 0)))
  exact Finset.analyticAt_fun_sum _ fun _ _ => analyticAt_dirDeriv (analyticAt_dirDeriv h _) _

/-- A single open patch on opposite sides of the reflection plane is
sufficient. The separated locus in three space dimensions is connected. -/
theorem laplacian3_first_of_germ {F : Config 2 4 → ℝ}
    (hf : AnalyticOnNhd ℝ F {x | Function.Injective x})
    {z : Config 2 4} (hz : Function.Injective z)
    (hg : ∀ᶠ y in 𝓝 z, laplacian3 (fun u => F ![u, y 1, y 2, y 3]) (y 0) = 0)
    {x : Config 2 4} (hx : Function.Injective x) :
    laplacian3 (fun u => F ![u, x 1, x 2, x 3]) (x 0) = 0 :=
  (analyticOnNhd_laplacian3_first hf).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := (0 : ℝ))) (isPreconnected_distinct_config 4) hz hg hx

end UniqueCFT
end
