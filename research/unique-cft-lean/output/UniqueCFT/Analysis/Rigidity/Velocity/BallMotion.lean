module

public import UniqueCFT.Analysis.Rigidity.Velocity.Points
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! Simultaneous control after analytic changes of variables. The
linear image estimated by the velocity is now the differential of an
analytic map. A separate scalar observation records the common rate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Ball

open Filter Set
open scoped Topology RealInnerProductSpace Classical

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι] {F : E → ℝ}

def Motion (F : E → ℝ) (C : ℝ) (x v : E) : Prop :=
  ‖v‖ ≤ C * ‖x‖ ∧ ⟪x,v⟫ ≤ -‖x‖^2 ∧ fderiv ℝ F x v ≤ -F x

theorem Motion.mono {C D : ℝ} {x v : E} (h : Motion F C x v) (hd : C ≤ D) :
    Motion F D x v :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _)),h.2⟩

variable [FiniteDimensional ℝ E]

theorem observations (hs : Simultaneous X) (A : ι → X → E) (R : X →L[ℝ] ℝ)
    (ha : ∀ i, AnalyticAt ℝ (A i) 0) (ha₀ : ∀ i, A i 0 = 0)
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) :
    ∃ C ≥ (1:ℝ), ∀ᶠ x in 𝓝 (0:X), ∃ V : X, ∃ k ∈ Icc (1:ℝ) C,
      R V = -k * R x ∧ ∀ i, Motion F C (A i x) (fderiv ℝ (A i) x V) := by
  let b := stdOrthonormalBasis ℝ E
  let L (i : ι) (j : Fin (Module.finrank ℝ E)) := ⇑(innerSL ℝ (b j)) ∘ A i
  let U : Finset (X → ℝ) := Finset.univ.image (fun i => F ∘ A i)
  let W : Finset (X → ℝ) :=
    Finset.univ.image (fun p : ι × Fin (Module.finrank ℝ E) => L p.1 p.2)
  have hh : ∀ f ∈ insert (⇑R) (U ∪ W), AnalyticAt ℝ f 0 ∧ f 0 = 0 := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl|h
    · exact ⟨R.analyticAt _,map_zero _⟩
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact ⟨hF.comp_of_eq (ha i) (ha₀ i),by rw [Function.comp_apply,ha₀,hz]⟩
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨((innerSL ℝ (b p.2)).analyticAt _).comp (ha p.1),by simp only [L,
      Function.comp_apply,ha₀,map_zero]⟩
  obtain ⟨C,hC,h⟩ := hs _ hh
  have ht : ∀ᶠ x in 𝓝 (0:X), ∀ i, AnalyticAt ℝ (A i) x ∧ AnalyticAt ℝ F (A i x) :=
    eventually_all.mpr fun i => (ha i).eventually_analyticAt.and
      ((ha i).continuousAt.tendsto.eventually ((ha₀ i).symm ▸ hF.eventually_analyticAt))
  refine ⟨C,hC,?_⟩
  filter_upwards [h,ht] with x hx hi
  obtain ⟨V,hV⟩ := hx
  obtain ⟨k,hk,hR⟩ := hV _ (Finset.mem_insert_self _ _)
  rw [R.hasFDerivAt.fderiv] at hR
  refine ⟨V,k,hk,hR,?_⟩
  intro i
  have hd := (hi i).1.differentiableAt.hasFDerivAt
  have hl (j) : ∃ r ∈ Icc (1:ℝ) C,
      ⟪b j,fderiv ℝ (A i) x V⟫ = -r*⟪b j,A i x⟫ := by
    have hm : L i j ∈ W := Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩
    obtain ⟨r,hr,he⟩ := hV _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ hm))
    unfold L at he
    rw [((innerSL ℝ (b j)).hasFDerivAt.comp x hd).fderiv] at he
    exact ⟨r,hr,he⟩
  have hp := coordinate_control b hC hl
  refine ⟨hp.2,hp.1,?_⟩
  have hm : F ∘ A i ∈ U := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨r,hr,he⟩ := hV _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ hm))
  rw [((hi i).2.differentiableAt.hasFDerivAt.comp x hd).fderiv] at he
  exact he.trans_le (by rw [neg_mul]; exact neg_le_neg (le_mul_of_one_le_left (hn _) hr.1))

end UniqueCFT.Rigidity.Velocity.Ball
end
