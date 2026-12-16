module

public import UniqueCFT.Analysis.Rigidity.Velocity.Goal
public import UniqueCFT.Analysis.Rigidity.Velocity.Detect
import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Tactic.Ring

/-! Relative speeds are auxiliary real unknowns. A common positive
cutoff controls their reciprocals, so deciding feasibility uses only
affine elimination and signs of analytic functions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Filter Set SignType
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Conditions (S : Finset (E → ℝ)) (x : E × ℝ) : Prop :=
  ∃ V : E, ∀ f ∈ S, ∃ k : ℝ, 1 ≤ k ∧ x.2*k ≤ 1 ∧ fderiv ℝ f x.1 V = -k*f x.1

namespace Conditions

variable {S : Finset (E → ℝ)}
    (h : ∀ f ∈ S, AnalyticAt ℝ f 0 ∧ f 0 = 0)

private def row (f : ↥S) : Row (E × ℝ) (E × (↥S → ℝ)) where
  val x u := fderiv ℝ f.val x.1 u.1+u.2 f*f.val x.1
  analytic u := by
    have ha := (h _ f.property).1
    have hh : AnalyticAt ℝ (fun z : E => fderiv ℝ f.val z u.1) 0 :=
      ((ContinuousLinearMap.apply ℝ ℝ u.1).analyticAt _).comp ha.fderiv
    exact (hh.comp (x := (0:E × ℝ)) analyticAt_fst).add
      (analyticAt_const.mul (ha.comp (x := (0:E × ℝ)) analyticAt_fst))
  linear x t u v := by
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      Prod.fst_zero,Prod.snd_zero,Pi.zero_apply,Pi.add_apply,Pi.smul_apply,map_zero,
      map_add,map_smul,smul_eq_mul]
    ring

private def opposite (p : Row (E × ℝ) (E × (↥S → ℝ))) :
    Row (E × ℝ) (E × (↥S → ℝ)) where
  val x v := -p.val x v
  analytic v := (p.analytic v).neg
  linear x t u v := by rw [p.linear]; ring

private def bottom (f : ↥S) : Row (E × ℝ) (E × (↥S → ℝ)) where
  val _ u := 1-u.2 f
  analytic _ := analyticAt_const
  linear x t u v := by
    simp only [Prod.snd_add,Prod.smul_snd,Prod.snd_zero,Pi.zero_apply,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

private def top (f : ↥S) : Row (E × ℝ) (E × (↥S → ℝ)) where
  val x u := x.2*u.2 f-1
  analytic _ := (analyticAt_snd.mul analyticAt_const).sub analyticAt_const
  linear x t u v := by
    simp only [Prod.snd_add,Prod.smul_snd,Prod.snd_zero,Pi.zero_apply,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

private def system : ↥S × Bool × Bool → Row (E × ℝ) (E × (↥S → ℝ))
  | (f,false,false) => row h f
  | (f,false,true) => opposite (row h f)
  | (f,true,false) => bottom f
  | (f,true,true) => top f

private theorem iff_feasible (x : E × ℝ) :
    Conditions S x ↔ ∃ v, ∀ i, (system h i).val x v ≤ 0 := by
  constructor
  · rintro ⟨V,hV⟩
    choose k hk using (fun f : ↥S => hV f.val f.property)
    refine ⟨(V,k),?_⟩
    rintro ⟨f,_|_,_|_⟩
    · change fderiv ℝ f.val x.1 V + k f*f.val x.1 ≤ 0
      rw [(hk f).2.2,neg_mul,neg_add_cancel]
    · change -(fderiv ℝ f.val x.1 V + k f*f.val x.1) ≤ 0
      rw [(hk f).2.2,neg_mul,neg_add_cancel,neg_zero]
    · exact sub_nonpos.mpr (hk f).1
    exact sub_nonpos.mpr (hk f).2.1
  rintro ⟨⟨V,k⟩,hV⟩
  refine ⟨V,fun f hf => ?_⟩
  let j : ↥S := ⟨f,hf⟩
  refine ⟨k j,sub_nonpos.mp (hV (j,true,false)),sub_nonpos.mp (hV (j,true,true)),?_⟩
  have he : fderiv ℝ f x.1 V + k j*f x.1 = 0 :=
    le_antisymm (hV (j,false,false)) (neg_nonpos.mp (hV (j,false,true)))
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left he

include h in
theorem detect [FiniteDimensional ℝ E] : ∃ s : Finset (E × ℝ → ℝ), (∀ f ∈ s, AnalyticAt ℝ f 0) ∧
    ∀ x y, (∀ f ∈ s, sign (f x) = sign (f y)) → Conditions S x → Conditions S y := by
  obtain ⟨s,hs,ht⟩ := Row.detect (system h)
  exact ⟨s,hs,fun x y he hx =>
    (iff_feasible h y).mpr (ht _ _ he ((iff_feasible h x).mp hx))⟩

end Conditions
end UniqueCFT.Rigidity.Velocity
end
