module

public import UniqueCFT.Analysis.Modular.Generation.Core
import Mathlib.Tactic.Module

/-!
# Detecting algebra inclusion inside a common ambient algebra

Only the ambient commutant is required cyclic. The two smaller
algebras need not be nested in either direction in advance.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Reverse

open Complex Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M N L : VonNeumannAlgebra E} {Ω : E}

theorem inclusion_of_space (h : Cyclic L.commutant Ω) (hm : M ≤ L) (hn : N ≤ L)
    (hi : localSpace M Ω ≤ localSpace N Ω) : M ≤ N := by
  have step (A : E →L[ℂ] E) (ha : A ∈ M) (hs : IsSelfAdjoint A) : A ∈ N := by
    have hh : A Ω ∈ closure (realOrbit N Ω : Set E) := hi (selfAdjoint_mem ha hs Ω)
    obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp hh
    choose X hX hsa he using
      (show ∀ i, ∃ B ∈ N, IsSelfAdjoint B ∧ B Ω = x i from hx)
    have hv : Tendsto (fun i => X i Ω) atTop (𝓝 (A Ω)) := by simpa only [he] using ht
    refine membership_of_graph_tendsto h (hm ha) (X := X)
      (fun i => ⟨hn (hX i),hX i⟩) hv ?_
    simpa only [fun i => (hsa i).star_eq, hs.star_eq] using hv
  intro A hA
  have h₁ := step (A + star A) (add_mem hA (star_mem hA))
    (by rw [IsSelfAdjoint, star_add, star_star, add_comm])
  have h₂ := step (I • (A - star A)) (M.toStarSubalgebra.smul_mem (sub_mem hA (star_mem hA)) _)
    (by rw [IsSelfAdjoint, star_smul, star_sub, star_star, ← neg_sub A, Complex.star_def,
      Complex.conj_I, neg_smul, smul_neg, neg_neg])
  have h₃ := N.toStarSubalgebra.smul_mem h₂ (-I)
  rw [← mul_smul, neg_mul, I_mul_I, neg_neg, one_smul] at h₃
  have h₄ := N.toStarSubalgebra.smul_mem (add_mem h₁ h₃) (1/2 : ℂ)
  rwa [show (1/2 : ℂ) • (A + star A + (A - star A)) = A by module] at h₄

end UniqueCFT.Modular.Reverse
end
