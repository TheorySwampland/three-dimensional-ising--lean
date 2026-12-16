module

public import UniqueCFT.Analysis.Rigidity.Velocity.Goal
public import UniqueCFT.Analysis.Rigidity.Velocity.Coordinate
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Data.Fintype.Sum

/-! Simultaneous velocities at finitely many points. Apply the scalar
inequalities to the function and to each linear coordinate of a finite
family of linear images. Projections and their differences then give
a single contraction speed bound for the entire configuration. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Filter Set
open scoped Topology RealInnerProductSpace Classical

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype ι] {F : E → ℝ}

theorem Simultaneous.images (hs : Simultaneous X) (A : ι → X →L[ℝ] E)
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) :
    ∃ C ≥ (1:ℝ), ∀ᶠ x in 𝓝 (0:X), ∃ V : X, ∀ i,
      ⟪A i x,A i V⟫ ≤ -‖A i x‖^2 ∧ ‖A i V‖ ≤ C*‖A i x‖ ∧
        fderiv ℝ F (A i x) (A i V) ≤ 0 := by
  let b := stdOrthonormalBasis ℝ E
  let L (i : ι) (j : Fin (Module.finrank ℝ E)) := (innerSL ℝ (b j)).comp (A i)
  let U : Finset (X → ℝ) := Finset.univ.image (fun i => F ∘ A i)
  let W : Finset (X → ℝ) :=
    Finset.univ.image (fun p : ι × Fin (Module.finrank ℝ E) => ⇑(L p.1 p.2))
  have hh : ∀ f ∈ U ∪ W, AnalyticAt ℝ f 0 ∧ f 0 = 0 := by
    intro f hf
    rcases Finset.mem_union.mp hf with h|h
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
  refine ⟨V,fun i => ?_⟩
  have hl (j) : ∃ k ∈ Icc (1:ℝ) C, ⟪b j,A i V⟫ = -k*⟪b j,A i x⟫ := by
    have hm : ⇑(L i j) ∈ W :=
      Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩
    obtain ⟨k,hk,he⟩ := hV _ (Finset.mem_union_right _ hm)
    rw [(L i j).hasFDerivAt.fderiv] at he
    exact ⟨k,hk,he⟩
  have hp := coordinate_control b hC hl
  refine ⟨hp.1,hp.2,?_⟩
  have hm : F ∘ A i ∈ U := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨k,hk,he⟩ := hV _ (Finset.mem_union_left _ hm)
  rw [((ha i).differentiableAt.hasFDerivAt.comp x (A i).hasFDerivAt).fderiv] at he
  exact he.trans_le (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (zero_le_one.trans hk.1)) (hn _))

theorem points (hs : Simultaneous (ι → E))
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) :
    ∃ C ≥ (1:ℝ), ∀ᶠ p in 𝓝 (0:ι → E), ∃ V : ι → E,
      (∀ i, ‖V i‖ ≤ C*‖p i‖ ∧ ⟪p i,V i⟫ ≤ -‖p i‖^2 ∧ fderiv ℝ F (p i) (V i) ≤ 0) ∧
      ∀ i j, ⟪p i-p j,V i-V j⟫ ≤ -‖p i-p j‖^2 ∧ ‖V i-V j‖ ≤ C*‖p i-p j‖ := by
  let A (i : ι) : (ι → E) →L[ℝ] E := ContinuousLinearMap.proj i
  let T : ι ⊕ (ι × ι) → (ι → E) →L[ℝ] E := Sum.elim A (fun ij => A ij.1-A ij.2)
  obtain ⟨C,hC,h⟩ := hs.images T hF hz hn
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with p hp
  obtain ⟨V,hV⟩ := hp
  exact ⟨V,fun i => ⟨(hV (.inl i)).2.1,(hV (.inl i)).1,(hV (.inl i)).2.2⟩,
    fun i j => ⟨(hV (.inr (i,j))).1,(hV (.inr (i,j))).2.1⟩⟩

end UniqueCFT.Rigidity.Velocity
end
