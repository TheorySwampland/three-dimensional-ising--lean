module

public import UniqueCFT.Entropy.TypeI.Coefficient
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.Linarith

/-! Choosing a countable orthonormal basis of one corner of a
complete matrix system. The ambient Hilbert space need not live in
the same universe as the resulting set of indices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.TypeI

open Filter
open scoped Topology

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open TopologicalSpace

namespace Units

variable (u : Units H ι) (o : ι)

structure Corner (u : Units H ι) (o : ι) where
  Index : Type
  vec : Index → H
  fixed : ∀ i, u.e o o (vec i) = vec i
  ortho : Orthonormal ℂ vec
  total : ∀ x : H, u.e o o x = x → HasSum (fun i => inner ℂ (vec i) x • vec i) x

private theorem countable_basis (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [SeparableSpace E] :
    ∃ I : Type, Nonempty (HilbertBasis I ℂ E) := by
  obtain ⟨w,b,_⟩ := exists_hilbertBasis ℂ E
  have hh : (0 : ℝ) < 1/3 := by norm_num
  choose n hn using fun i => (denseRange_denseSeq E).exists_dist_lt (b i) hh
  have hi : Function.Injective n := by
    intro i j h
    by_contra he
    have hp := hn j
    rw [← h] at hp
    have ht := dist_triangle_right (b i) (b j) (denseSeq E (n i))
    have hu : 1 ≤ dist (b i) (b j) := by
      have hv := norm_inner_le_norm (𝕜 := ℂ) (b i) (b i - b j)
      rw [inner_sub_right,b.orthonormal.2 he,sub_zero,inner_self_eq_norm_sq_to_K,
        b.orthonormal.1 i] at hv
      simpa [dist_eq_norm] using hv
    linarith only [ht,hu,hn i,hp]
  exact ⟨Set.range n,⟨b.reindex (Equiv.ofInjective n hi)⟩⟩

theorem corner [SeparableSpace H] : Nonempty (Corner u o) := by
  let E := (u.e o o - 1).ker
  have he : ∀ x : H, x ∈ E ↔ u.e o o x = x := by
    intro x
    change (u.e o o x - x = 0) ↔ _
    exact sub_eq_zero
  let : CompleteSpace E := (u.e o o - 1).isClosed_ker.completeSpace_coe
  obtain ⟨I,⟨b⟩⟩ := countable_basis E
  refine ⟨⟨I,fun i => (b i).val,fun i => (he _).mp (b i).property,
    ⟨fun i => b.orthonormal.1 i, fun _ _ h => b.orthonormal.2 h⟩,?_⟩⟩
  intro x hx
  have ht := (b.hasSum_repr ⟨x,(he x).mpr hx⟩).mapL E.subtypeL
  simp only [HilbertBasis.repr_apply_apply,map_smul] at ht
  exact ht

end Units
end UniqueCFT.Entropy.TypeI
end
