module

public import UniqueCFT.Analysis.Rigidity.Axis
public import UniqueCFT.Analysis.Rigidity.GraphCost
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Analytic elimination of one coordinate of the residual. The
reduced equation is the restriction of the remaining coordinates to
the zero level of the eliminated coordinate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Axis

open Filter Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : E →L[ℝ] E} (a : Axis L) {p : E} {f : E → E}

def forward (f : E → E) (x : E) := (a.drop x,a.read (f x))

theorem forward_zero (hz : f p = 0) : a.forward f p = (a.drop p,0) := by
  rw [forward,hz,map_zero]

theorem forward_analytic (hf : AnalyticAt ℝ f p) : AnalyticAt ℝ (a.forward f) p :=
  (a.drop.analyticAt _).prod ((a.read.analyticAt _).comp hf)

theorem forward_derivative (hd : HasStrictFDerivAt f L p) :
    HasStrictFDerivAt (a.forward f) (a.equivalence : E →L[ℝ] a.Slice × ℝ) p := by
  rw [a.equivalence_eq]
  exact a.drop.hasStrictFDerivAt.prodMk (a.read.hasStrictFDerivAt.comp p hd)

structure Reduction (f : E → E) (p : E) where
  lift : a.Slice × ℝ → E
  root : lift (a.drop p,0) = p
  analytic : AnalyticAt ℝ lift (a.drop p,0)
  derivative : HasStrictFDerivAt lift
    (a.equivalence.symm : a.Slice × ℝ →L[ℝ] E) (a.drop p,0)
  left : ∀ᶠ x in 𝓝 p, lift (a.forward f x) = x
  right : ∀ᶠ z in 𝓝 (a.drop p,(0:ℝ)), a.forward f (lift z) = z

theorem reduce (hf : AnalyticAt ℝ f p) (hz : f p = 0) (hd : HasFDerivAt f L p) :
    Nonempty (a.Reduction f p) := by
  have hs := (hf.contDiffAt (n := 1)).hasStrictFDerivAt hd one_ne_zero
  have hu := a.forward_derivative hs
  let R := hu.localInverse (a.forward f) a.equivalence p
  have he := a.forward_zero hz
  refine ⟨⟨R,?_,?_,?_,hu.eventually_left_inverse,?_⟩⟩
  · rw [← he]
    exact hu.localInverse_apply_image
  · rw [← he]
    exact (hu.toOpenPartialHomeomorph (a.forward f)).analyticAt_symm'
      hu.mem_toOpenPartialHomeomorph_source (a.forward_analytic hf) (i := a.equivalence)
      hu.hasFDerivAt.fderiv
  · rw [← he]
    exact hu.to_localInverse
  · rw [← he]
    exact hu.eventually_right_inverse

namespace Reduction

variable {a} (R : a.Reduction f p)

def k (z : a.Slice × ℝ) := a.drop (f (R.lift z))

def g (u : a.Slice) := R.k (u,0)

theorem pair : ∀ᶠ z in 𝓝 (a.drop p,(0:ℝ)), a.split (f (R.lift z)) = (R.k z,z.2) := by
  filter_upwards [R.right] with z hz
  have he := congrArg Prod.snd hz
  exact Prod.ext rfl he

theorem analytic_k (hf : AnalyticAt ℝ f p) : AnalyticAt ℝ R.k (a.drop p,0) :=
  (a.drop.analyticAt _).comp (hf.comp_of_eq R.analytic R.root)

theorem analytic_g (hf : AnalyticAt ℝ f p) : AnalyticAt ℝ R.g (a.drop p) :=
  (R.analytic_k hf).comp (f := fun u => (u,0)) (x := a.drop p) (analyticAt_id.prod analyticAt_const)

theorem zero_g (hz : f p = 0) : R.g (a.drop p) = 0 := by
  rw [g,k,R.root,hz,map_zero]

theorem pair_at (hf : AnalyticAt ℝ f p) :
    ∀ᶠ u in 𝓝 (a.drop p), AnalyticAt ℝ R.g u ∧ AnalyticAt ℝ R.k (u,0) ∧
      AnalyticAt ℝ R.lift (u,0) ∧ (fderiv ℝ R.lift (u,0)).IsInvertible ∧
      ∀ᶠ z in 𝓝 (u,(0:ℝ)), a.split (f (R.lift z)) = (R.k z,z.2) := by
  have ht : Tendsto (fun u : a.Slice => (u,(0:ℝ))) (𝓝 (a.drop p)) (𝓝 (a.drop p,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hi : (fderiv ℝ R.lift (a.drop p,0)).IsInvertible :=
    ⟨a.equivalence.symm,R.derivative.hasFDerivAt.fderiv.symm⟩
  exact (R.analytic_g hf).eventually_analyticAt.and (ht.eventually
    ((R.analytic_k hf).eventually_analyticAt.and (R.analytic.eventually_analyticAt.and
      ((R.analytic.fderiv.continuousAt.eventually hi.eventually_nhds).and
        (eventually_eventually_nhds.mpr R.pair)))))

theorem pull (hf : AnalyticAt ℝ f p) :
    ∀ᶠ x in 𝓝 p, f x = 0 → R.lift (a.drop x,0) = x ∧ R.g (a.drop x) = 0 ∧
      AnalyticAt ℝ R.g (a.drop x) ∧
      (LocalContraction (fun u => ‖R.g (a.drop x+u)‖) →
        LocalContraction (fun y => ‖f (x+y)‖)) := by
  filter_upwards [R.left,(a.drop.continuous.tendsto p).eventually (R.pair_at hf)] with x hX hx
  intro hz
  rw [a.forward_zero hz] at hX
  obtain ⟨hg,hk,hl,⟨L',hL'⟩,he⟩ := hx
  refine ⟨hX,by rw [g,k,hX,hz,map_zero],hg,?_⟩
  intro hc
  let X : a.Slice × ℝ := (a.drop x,0)
  let G (z : a.Slice × ℝ) := R.lift (X+z)-x
  have h₀ : G 0 = 0 := by rw [show G 0 = R.lift (X+0)-x from rfl,add_zero,hX,sub_self]
  have hd : HasStrictFDerivAt G (L' : a.Slice × ℝ →L[ℝ] E) 0 := by
    have ht : HasStrictFDerivAt R.lift (L' : a.Slice × ℝ →L[ℝ] E) (X+0) := by
      rw [add_zero,hL']
      exact (hl.contDiffAt (n := 1)).hasStrictFDerivAt_fderiv one_ne_zero
    have h := ht.comp 0 ((hasStrictFDerivAt_id (𝕜 := ℝ) (0:a.Slice × ℝ)).const_add X)
    rw [ContinuousLinearMap.comp_id] at h
    exact h.sub_const x
  apply LocalContraction.image_of_strict (G := G) _ (fun _ => norm_nonneg _) h₀ hd
  have ht : Tendsto (fun z : a.Slice × ℝ => X+z) (𝓝 0) (𝓝 X) := by
    have hu : Continuous (fun z : a.Slice × ℝ => X+z) := continuous_const.add continuous_id
    simpa only [add_zero] using hu.tendsto 0
  have hw : ∀ᶠ z in 𝓝 ((0:a.Slice),(0:ℝ)),
      a.split (f (x+G z)) = (R.k (a.drop x+z.1,z.2),z.2) := by
    filter_upwards [ht.eventually he] with ⟨z,t⟩ hz
    simpa only [G,add_sub_cancel,X,Prod.mk_add_mk,zero_add] using hz
  exact LocalContraction.graph a.split hk hw hc

end Reduction
end UniqueCFT.Rigidity.Axis
end
