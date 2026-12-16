module

public import UniqueCFT.Analysis.Rigidity.Velocity.Points
public import UniqueCFT.Analysis.Rigidity.Velocity.Refine
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.Linarith

/-! Synchronized positive velocities for linear and scalar observations.
The scalar family can include constraints that vanish on the sample. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Filter
open scoped Topology RealInnerProductSpace Classical

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype ι] {F : E → ℝ}

theorem Simultaneous.probe (hs : Simultaneous X) (A : ι → X →L[ℝ] E)
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (S : Finset (X → ℝ)) (hS : ∀ f ∈ S, AnalyticAt ℝ f 0 ∧ f 0 = 0) :
    ∃ C ≥ (1:ℝ), ∀ᶠ x in 𝓝 (0:X), ∃ V : X,
      (∀ i, A i V ∈ body F C (A i x)) ∧
      ∀ f ∈ S, ∃ k ∈ Icc (1:ℝ) C, fderiv ℝ f x V = k*f x := by
  let b := stdOrthonormalBasis ℝ E
  let L (i : ι) (j : Fin (Module.finrank ℝ E)) := (innerSL ℝ (b j)).comp (A i)
  let U : Finset (X → ℝ) := Finset.univ.image (fun i => F ∘ A i)
  let W : Finset (X → ℝ) :=
    Finset.univ.image (fun p : ι × Fin (Module.finrank ℝ E) => ⇑(L p.1 p.2))
  have hh : ∀ f ∈ S ∪ (U ∪ W), AnalyticAt ℝ f 0 ∧ f 0 = 0 := by
    intro f hf
    rcases Finset.mem_union.mp hf with h|h
    · exact hS f h
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact ⟨hF.comp_of_eq ((A i).analyticAt _) (map_zero _),by rw [Function.comp_apply,map_zero,hz]⟩
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨(L p.1 p.2).analyticAt _,map_zero _⟩
  obtain ⟨C,hC,h⟩ := hs _ hh
  have ht : ∀ᶠ x in 𝓝 (0:X), ∀ i, AnalyticAt ℝ F (A i x) :=
    eventually_all.mpr fun i =>
      ((A i).continuous.tendsto' 0 0 (map_zero _)).eventually hF.eventually_analyticAt
  refine ⟨C,hC,?_⟩
  filter_upwards [h,ht] with x hx ha
  obtain ⟨V,hV⟩ := hx
  refine ⟨-V,fun i => ?_,fun f hf => ?_⟩
  · have hl (j) : ∃ k ∈ Icc (1:ℝ) C, ⟪b j,A i V⟫ = -k*⟪b j,A i x⟫ := by
      have hm : ⇑(L i j) ∈ W :=
        Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩
      obtain ⟨k,hk,he⟩ := hV _ (Finset.mem_union_right _ (Finset.mem_union_right _ hm))
      rw [(L i j).hasFDerivAt.fderiv] at he
      exact ⟨k,hk,he⟩
    have hp := coordinate_control b hC hl
    rw [body,mem_ofPred_eq,map_neg,norm_neg,inner_neg_right,map_neg]
    refine ⟨hp.2,by linarith only [hp.1],?_⟩
    have hm : F ∘ A i ∈ U := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨k,hk,he⟩ := hV _ (Finset.mem_union_right _ (Finset.mem_union_left _ hm))
    rw [((ha i).differentiableAt.hasFDerivAt.comp x (A i).hasFDerivAt).fderiv] at he
    exact neg_nonneg.mpr (he.trans_le (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (zero_le_one.trans hk.1)) (hn _)))
  obtain ⟨k,hk,he⟩ := hV _ (Finset.mem_union_left _ hf)
  exact ⟨k,hk,by rw [map_neg,he,neg_mul,neg_neg]⟩

theorem compact_parameter {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {a : A} {T : Set B} (hc : IsCompact T)
    (P : ℝ → A → B → Prop)
    (hm : ∀ C D x q, C ≤ D → P C x q → P D x q)
    (hl : ∀ q ∈ T, ∃ C ≥ (1:ℝ), ∀ᶠ z in 𝓝 (a,q), P C z.1 z.2) :
    ∃ C ≥ (1:ℝ), ∀ᶠ x in 𝓝 a, ∀ q ∈ T, P C x q := by
  apply hc.induction_on (p := fun U => ∃ C ≥ (1:ℝ), ∀ᶠ x in 𝓝 a, ∀ q ∈ U, P C x q)
  · exact ⟨1,le_rfl,by simp⟩
  · rintro U V hu ⟨C,hC,h⟩
    exact ⟨C,hC,h.mono fun _ hv q hq => hv q (hu hq)⟩
  · rintro U V ⟨C,hC,h⟩ ⟨D,_,k⟩
    refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
    filter_upwards [h,k] with x hu hv q hq
    rcases hq with hu'|hv'
    · exact hm _ _ _ _ (le_max_left _ _) (hu q hu')
    exact hm _ _ _ _ (le_max_right _ _) (hv q hv')
  intro q hq
  obtain ⟨C,hC,h⟩ := hl q hq
  rw [nhds_prod_eq] at h
  obtain ⟨U,hu,hh⟩ := Filter.mem_prod_iff_right.mp h
  exact ⟨U,mem_nhdsWithin_of_mem_nhds hu,C,hC,hh⟩

end UniqueCFT.Rigidity.Velocity
end
