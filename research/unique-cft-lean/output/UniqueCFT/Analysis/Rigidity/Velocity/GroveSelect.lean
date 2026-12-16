module

public import UniqueCFT.Analysis.Rigidity.Velocity.GroveLine
import Mathlib.Analysis.Normed.Module.Normalize

/-! A finite-dimensional selection bound on a finite subset of the
line with arbitrary multiplicities. The local sample size is fixed
before the depth or branching data of a tree are chosen. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Grove

open Finset
open scoped Classical

theorem selection (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ N : ℕ, ∃ D ≥ (1:ℝ), ∀ {ι : Type*} [Fintype ι]
      (x : ι → ℝ) (K : ι → Set E) (L : ℝ), (∀ i, IsCompact (K i)) →
      (∀ i, Convex ℝ (K i)) → 0 ≤ L →
      (∀ s : Finset ι, s.card ≤ N →
        ∃ W : ι → E, (∀ i ∈ s, W i ∈ K i) ∧
          ∀ i j, i ∈ s → j ∈ s → ‖W i-W j‖ ≤ L*|x i-x j|) →
      ∃ V : ι → E, (∀ i, V i ∈ K i) ∧
        ∀ i j, ‖V i-V j‖ ≤ (D*L)*|x i-x j| := by
  obtain ⟨N,D,hD,h⟩ := Path.selection E
  refine ⟨N+1,max 1 D,le_max_left _ _,?_⟩
  intro ι _ x K L hk hc hL hs
  rcases subsingleton_or_nontrivial E with ht|ht
  · refine ⟨fun _ => 0,fun i => ?_,fun i j => ?_⟩
    · obtain ⟨W,hW,_⟩ := hs {i} (by simp)
      exact (Subsingleton.elim (W i) (0:E)) ▸ hW i (mem_singleton_self i)
    rw [sub_zero,norm_zero]
    exact mul_nonneg (mul_nonneg (hD.trans (le_max_right _ _)) hL) (abs_nonneg _)
  rcases isEmpty_or_nonempty ι with hi|hi
  · exact ⟨fun _ => 0,fun i => isEmptyElim i,fun i => isEmptyElim i⟩
  obtain ⟨e,he⟩ := exists_ne (0:E)
  let u := NormedSpace.normalize e
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize he
  obtain ⟨n,f,g,hg,hfg,hx⟩ := sorted x
  let p := fun i => x (f i) • u
  have ha : Path.Samples p (K ∘ f) n N L := by
    intro s hsize _
    obtain ⟨W,hW,hw⟩ := hs (s.image f) (card_image_le.trans hsize)
    refine ⟨W ∘ f,fun i hi => hW _ (mem_image_of_mem _ hi),fun i j hi hj => ?_⟩
    unfold p
    rw [line_dist hu]
    exact hw _ _ (mem_image_of_mem _ hj) (mem_image_of_mem _ hi)
  obtain ⟨V,hV,hb⟩ := h n p (K ∘ f) L (fun i _ => hk (f i)) (fun i _ => hc (f i)) hL ha
  have hb' (i) (hi : i < n) : ‖V (i+1)-V i‖ ≤ D*L*|x (f (i+1))-x (f i)| := by
    simpa only [p,line_dist hu] using hb i hi
  refine ⟨V ∘ g,fun i => ?_,fun i j => ?_⟩
  · simpa only [Function.comp_apply,hfg] using hV (g i) (hg i)
  have he' := linear_all (x := x ∘ f) hx hb' (hg i) (hg j)
  simp only [Function.comp_apply,hfg] at he'
  exact he'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hL) (abs_nonneg _))

end UniqueCFT.Rigidity.Velocity.Grove
end
