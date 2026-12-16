module

public import UniqueCFT.Analysis.Rigidity.Velocity.BallMotion
public import UniqueCFT.Analysis.Rigidity.Velocity.AngularProbe

/-! Simultaneous observation of a finite family of configurations
and of all their radii. The scalar tests may include relations
between radii as well as the radii themselves. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Ball

open Set Filter
open scoped Topology RealInnerProductSpace Classical

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype ι] {F : E → ℝ}

theorem joint_observations (hs : Simultaneous X) (A : ι → X → E)
    (ha : ∀ i, AnalyticAt ℝ (A i) 0) (h0 : ∀ i, A i 0 = 0)
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (S : Finset (X → ℝ)) (hS : ∀ f ∈ S, AnalyticAt ℝ f 0 ∧ f 0 = 0) :
    ∃ C ≥ (1:ℝ), ∀ᶠ z in 𝓝 (0:X), ∃ v : X,
      (∀ i, Motion F C (A i z) (fderiv ℝ (A i) z v)) ∧
      ∀ f ∈ S, ∃ k ∈ Icc (1:ℝ) C, fderiv ℝ f z v = -k*f z := by
  let b := stdOrthonormalBasis ℝ E
  let L (i : ι) (j : Fin (Module.finrank ℝ E)) := ⇑(innerSL ℝ (b j)) ∘ A i
  let U := Finset.univ.image (fun i => F ∘ A i)
  let W := Finset.univ.image (fun p : ι × Fin (Module.finrank ℝ E) => L p.1 p.2)
  have hh : ∀ f ∈ S ∪ (U ∪ W), AnalyticAt ℝ f 0 ∧ f 0 = 0 := by
    intro f hf
    rcases Finset.mem_union.mp hf with h|h
    · exact hS f h
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact ⟨hF.comp_of_eq (ha i) (h0 i),by rw [Function.comp_apply,h0,hz]⟩
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨((innerSL ℝ (b p.2)).analyticAt _).comp (ha p.1),
      by simp only [L,Function.comp_apply,h0,map_zero]⟩
  obtain ⟨C,hC,h⟩ := hs _ hh
  have ht : ∀ᶠ z in 𝓝 (0:X), ∀ i, AnalyticAt ℝ (A i) z ∧ AnalyticAt ℝ F (A i z) :=
    eventually_all.mpr fun i =>
      (ha i).eventually_analyticAt.and
        ((ha i).continuousAt.tendsto.eventually ((h0 i).symm ▸ hF.eventually_analyticAt))
  refine ⟨C,hC,?_⟩
  filter_upwards [h,ht] with z hx hi
  obtain ⟨v,hv⟩ := hx
  refine ⟨v,fun i => ?_,fun f hf => hv f (Finset.mem_union_left _ hf)⟩
  have hd := (hi i).1.differentiableAt.hasFDerivAt
  have hl (j) : ∃ k ∈ Icc (1:ℝ) C,
      ⟪b j,fderiv ℝ (A i) z v⟫ = -k*⟪b j,A i z⟫ := by
    have hm : L i j ∈ W := Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩
    obtain ⟨k,hk,he⟩ := hv _ (Finset.mem_union_right _ (Finset.mem_union_right _ hm))
    unfold L at he
    rw [((innerSL ℝ (b j)).hasFDerivAt.comp z hd).fderiv] at he
    exact ⟨k,hk,he⟩
  have hp := coordinate_control b hC hl
  refine ⟨hp.2,hp.1,?_⟩
  obtain ⟨k,hk,he⟩ := hv (F ∘ A i) (Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  rw [((hi i).2.differentiableAt.hasFDerivAt.comp z hd).fderiv] at he
  exact he.trans_le (by rw [neg_mul]; exact neg_le_neg (le_mul_of_one_le_left (hn _) hk.1))

end UniqueCFT.Rigidity.Velocity.Ball
end
