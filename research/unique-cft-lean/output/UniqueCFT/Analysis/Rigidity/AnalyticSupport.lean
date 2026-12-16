module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Data.Nat.Find

/-! Local analytic coordinates in which a prescribed set lies in a
linear subspace. Choose the least possible dimension, allowing the
base point to vary in the set. A scalar analytic function vanishing
on that set must then have vanishing tangential derivative there.
Otherwise its zero set supplies one more coordinate to remove. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure AnalyticSupport (A : Set E) where
  point : E
  mem : point ∈ A
  read : E → E
  zero : read point = 0
  analytic : AnalyticAt ℝ read point
  regular : (fderiv ℝ read point).IsInvertible
  plane : Submodule ℝ E
  contains : ∀ᶠ x in 𝓝 point, x ∈ A → read x ∈ plane

namespace AnalyticSupport

variable {A : Set E} (p : AnalyticSupport A)

def full {a : E} (ha : a ∈ A) : AnalyticSupport A where
  point := a
  mem := ha
  read x := x-a
  zero := sub_self _
  analytic := analyticAt_id.sub analyticAt_const
  regular := by
    rw [fderiv_sub_const]
    exact ⟨ContinuousLinearEquiv.refl ℝ E, (hasFDerivAt_id (𝕜 := ℝ) a).fderiv.symm⟩
  plane := ⊤
  contains := .of_forall fun _ _ => Submodule.mem_top

def Least : Prop := ∀ u : AnalyticSupport A, Module.finrank ℝ p.plane ≤ Module.finrank ℝ u.plane

theorem exists_least (ha : A.Nonempty) : ∃ p : AnalyticSupport A, p.Least := by
  classical
  obtain ⟨a,ham⟩ := ha
  have h : ∃ n : ℕ, ∃ u : AnalyticSupport A, Module.finrank ℝ u.plane = n :=
    ⟨_,full ham,rfl⟩
  obtain ⟨u,hu⟩ := Nat.find_spec h
  exact ⟨u, fun z => hu.le.trans (Nat.find_min' h ⟨z,rfl⟩)⟩

def Vanishes (g : E → ℝ) : Prop :=
  ∀ᶠ x in 𝓝 p.point, x ∈ A → g (p.read x) = 0

variable [FiniteDimensional ℝ E]

theorem nearby_regular :
    ∀ᶠ x in 𝓝 p.point, (fderiv ℝ p.read x).IsInvertible := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ _
  exact p.analytic.fderiv.continuousAt.eventually p.regular.eventually_nhds

omit [FiniteDimensional ℝ E] in
theorem extend (g : E → ℝ) (F : E → E) (a : E)
    (ha : AnalyticAt ℝ F a) (hg : AnalyticAt ℝ g (F a))
    (hz : g (F a) = 0) (hF : (fderiv ℝ F a).IsInvertible)
    {V : Submodule ℝ E} {u : E} (hu : u ∈ V) (h : fderiv ℝ g (F a) u ≠ 0) :
    ∃ H : E → E, AnalyticAt ℝ H a ∧ H a = 0 ∧ (fderiv ℝ H a).IsInvertible ∧
      ∀ y, g (F y) = 0 → F y-F a ∈ V →
        H y ∈ V ⊓ (fderiv ℝ g (F a)).ker := by
  let L := fderiv ℝ g (F a)
  let w := (L u)⁻¹ • u
  have hw : w ∈ V := V.smul_mem _ hu
  have he : L w = 1 := by
    rw [show w = (L u)⁻¹ • u from rfl,map_smul,smul_eq_mul,inv_mul_cancel₀ h]
  let J := fderiv ℝ F a
  let X := fun y => F y-F a
  let k := fun y => g (F y)-L (X y)
  let H := fun y => X y+k y • w
  have hX : AnalyticAt ℝ X a := ha.sub analyticAt_const
  have hk : AnalyticAt ℝ k a := (hg.comp ha).sub ((L.analyticAt _).comp hX)
  have dX : HasFDerivAt X J a := ha.differentiableAt.hasFDerivAt.sub_const _
  have dk : HasFDerivAt k (0 : E →L[ℝ] ℝ) a := by
    have h₁ : HasFDerivAt (fun y => g (F y)) (L.comp J) a :=
      hg.differentiableAt.hasFDerivAt.comp _ ha.differentiableAt.hasFDerivAt
    have h₂ : HasFDerivAt (fun y => L (X y)) (L.comp J) a := L.hasFDerivAt.comp _ dX
    simpa only [sub_self] using! h₁.sub h₂
  have dH : HasFDerivAt H J a := by
    simpa only [ContinuousLinearMap.zero_smulRight,add_zero] using! dX.add (dk.smul_const w)
  refine ⟨H,hX.add (hk.smul analyticAt_const),by simp [H,k,X,hz],by rw [dH.fderiv]; exact hF,?_⟩
  intro y hy hy'
  refine ⟨V.add_mem hy' (V.smul_mem _ hw),?_⟩
  change L (X y+k y • w) = 0
  rw [map_add,map_smul,he,smul_eq_mul,mul_one]
  simp [k,hy]

theorem Least.derivative {p : AnalyticSupport A} (hp : p.Least)
    {g : E → ℝ} (hg : AnalyticAt ℝ g 0) (hz : p.Vanishes g)
    {u : E} (hu : u ∈ p.plane) :
    p.Vanishes (fun x => fderiv ℝ g x u) := by
  have ht : Tendsto p.read (𝓝 p.point) (𝓝 0) := by
    simpa only [p.zero] using p.analytic.continuousAt.tendsto
  unfold Vanishes at hz ⊢
  filter_upwards [p.nearby_regular,p.analytic.eventually_analyticAt,
    ht.eventually hg.eventually_analyticAt,eventually_eventually_nhds.mpr p.contains,
    eventually_eventually_nhds.mpr hz] with x hR ha hg' hb hz'
  intro hx
  by_contra h
  obtain ⟨H,hA,h₀,hI,hplane⟩ := extend g p.read x ha hg' (hz'.self_of_nhds hx) hR hu h
  let V := p.plane ⊓ (fderiv ℝ g (p.read x)).ker
  have hV : V < p.plane := by
    refine lt_of_le_not_ge inf_le_left ?_
    intro hle
    exact h (hle hu).2
  have hP : ∀ᶠ y in 𝓝 x, y ∈ A → H y ∈ V := by
    filter_upwards [hb,hz'] with y hy hz'' hy'
    exact hplane y (hz'' hy') (p.plane.sub_mem (hy hy') (hb.self_of_nhds hx))
  exact (Submodule.finrank_lt_finrank_of_lt hV).not_ge
    (hp ⟨x,hx,H,h₀,hA,hI,V,hP⟩)

end AnalyticSupport
end UniqueCFT.Rigidity
end
