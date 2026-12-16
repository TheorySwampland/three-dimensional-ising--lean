module

public import UniqueCFT.Analysis.Modular.Algebra
public import UniqueCFT.Analysis.Modular.Invariant
import Mathlib.Tactic.Module

/-! The bounded algebra is a graph core for the Tomita involution.
Approximate the two real parts independently and recombine them with
opposite signs of the imaginary component. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Complex Filter ClosedSubmodule
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω x y : E}

theorem realOrbit_approx (hx : x ∈ localSpace M Ω) :
    ∃ A : ℕ → E →L[ℂ] E, (∀ n, A n ∈ M) ∧ (∀ n, IsSelfAdjoint (A n)) ∧
      Tendsto (fun n => A n Ω) atTop (𝓝 x) := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp
    (show x ∈ closure (realOrbit M Ω : Set E) from hx)
  choose A hA ha he using show ∀ n, ∃ A ∈ M, IsSelfAdjoint A ∧ A Ω = u n from hu
  exact ⟨A,hA,ha,ht.congr fun n => (he n).symm⟩

theorem graph_approx (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (hg : Graph (standard h h') x y) :
    ∃ A : ℕ → E →L[ℂ] E, (∀ n, A n ∈ M) ∧
      Tendsto (fun n => A n Ω) atTop (𝓝 x) ∧
      Tendsto (fun n => star (A n) Ω) atTop (𝓝 y) := by
  obtain ⟨v,hv,he⟩ := mem_mulI_iff.mp hg.2
  obtain ⟨A,hA,ha,hx⟩ := realOrbit_approx (show x + y ∈ localSpace M Ω from hg.1)
  obtain ⟨B,hB,hb,hy⟩ := realOrbit_approx (show v ∈ localSpace M Ω from hv)
  have hi := hy.const_smul I
  rw [← he] at hi
  let Z (n : ℕ) := (1/2 : ℂ) • (A n + I • B n)
  refine ⟨Z, fun n => M.toStarSubalgebra.smul_mem
    (add_mem (hA n) (M.toStarSubalgebra.smul_mem (hB n) _)) _, ?_, ?_⟩
  · have hl := (hx.add hi).const_smul (1/2 : ℂ)
    rw [show (1/2 : ℂ) • (x + y + (x - y)) = x by module] at hl
    exact hl
  · have hl := (hx.sub hi).const_smul (1/2 : ℂ)
    rw [show (1/2 : ℂ) • (x + y - (x - y)) = y by module] at hl
    refine hl.congr fun n => ?_
    simp only [Z, star_smul, star_add, (ha n).star_eq, (hb n).star_eq,
      star_div₀, star_one, star_ofNat, Complex.star_def, Complex.conj_I,
      neg_smul, smul_apply, add_apply, neg_apply, sub_eq_add_neg]

/-- The projection of a vector in the first copy lies in the graph. -/
theorem transform_graph (S : StandardSubspace E) (z : E) :
    Graph S (transform S z) (flip S z) := by
  rw [graph_iff, flip_flip, flip_transform, transform_complement]
  exact ⟨rfl,rfl⟩

end UniqueCFT.Modular
end
