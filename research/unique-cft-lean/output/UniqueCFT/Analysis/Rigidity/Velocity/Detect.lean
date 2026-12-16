module

public import UniqueCFT.Analysis.Rigidity.Velocity.Row

/-! Existence of a simultaneous velocity satisfying any finite
system of affine inequalities is detected by finitely many signs
of real analytic functions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Row

open Set Filter SignType
open scoped Topology Classical

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup V] [Module ℝ V]

theorem detect_span (S : Finset V) {ι : Type*} [Fintype ι] (P : ι → Row E V) :
    ∃ s : Finset (E → ℝ), (∀ f ∈ s, AnalyticAt ℝ f 0) ∧
      ∀ x y : E, (∀ f ∈ s, sign (f x) = sign (f y)) → ∀ A : ι → Prop,
        feasible P A S x → feasible P A S y := by
  induction S using Finset.induction_on generalizing ι with
  | empty =>
    let e (i : ι) := fun x => (P i).val x 0
    refine ⟨Finset.univ.image e,?_,?_⟩
    · intro f hf
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
      exact (P i).analytic 0
    intro x y h A hx
    obtain ⟨v,hv,hw⟩ := hx
    have hv' : v = 0 := by simpa using hv
    subst v
    refine ⟨0,Submodule.zero_mem _,fun i hi => le_of_not_gt fun hh => ?_⟩
    have he := h (e i) (Finset.mem_image_of_mem e (Finset.mem_univ i))
    exact (hw i hi).not_gt (sign_eq_one_iff.mp (he.trans (sign_eq_one_iff.mpr hh)))
  | @insert u S _ ih =>
    obtain ⟨s,hs,ht⟩ := ih (reduced P u)
    let e (i : ι) := (P i).slope u
    refine ⟨s ∪ Finset.univ.image e,?_,?_⟩
    · intro f hf
      rcases Finset.mem_union.mp hf with hf|hf
      · exact hs f hf
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
      exact (P i).analytic_slope u
    intro x y h A hx
    have he (i : ι) := h (e i)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem e (Finset.mem_univ i)))
    rw [project,active_eq P u A he] at hx
    rw [project]
    exact ht x y (fun f hf => h f (Finset.mem_union_left _ hf)) _ hx

theorem detect [Module.Finite ℝ V] {ι : Type*} [Fintype ι] (P : ι → Row E V) :
    ∃ s : Finset (E → ℝ), (∀ f ∈ s, AnalyticAt ℝ f 0) ∧
      ∀ x y : E, (∀ f ∈ s, sign (f x) = sign (f y)) →
        (∃ v, ∀ i, (P i).val x v ≤ 0) → ∃ v, ∀ i, (P i).val y v ≤ 0 := by
  obtain ⟨S,hS⟩ := Module.Finite.fg_top (R := ℝ) (M := V)
  obtain ⟨s,hs,ht⟩ := detect_span S P
  refine ⟨s,hs,fun x y h => ?_⟩
  simpa only [feasible,hS,Submodule.mem_top,true_implies,true_and] using
    ht x y h (fun _ => True)

end UniqueCFT.Rigidity.Velocity.Row
end
