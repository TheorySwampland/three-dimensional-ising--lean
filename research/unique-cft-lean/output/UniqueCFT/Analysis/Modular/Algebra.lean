module

public import UniqueCFT.Analysis.Modular.Graph
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Module

/-! A cyclic vacuum for a von Neumann algebra and its commutant gives
a standard real subspace. Both operator graphs embed in the appropriate
Tomita graph. This step uses only cyclicity and commutation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Complex ClosedSubmodule
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Cyclicity for the given algebra at the given vector. -/
abbrev Cyclic (M : VonNeumannAlgebra E) (Ω : E) :=
  DenseRange (fun A : M => (A.val : E →L[ℂ] E) Ω)

/-- The real vacuum orbit of self-adjoint bounded operators. -/
def realOrbit (M : VonNeumannAlgebra E) (Ω : E) : Submodule ℝ E where
  carrier := {x | ∃ A ∈ M, IsSelfAdjoint A ∧ A Ω = x}
  zero_mem' := ⟨0, zero_mem M, IsSelfAdjoint.zero _, rfl⟩
  add_mem' := by
    rintro _ _ ⟨A,hA,ha,rfl⟩ ⟨B,hB,hb,rfl⟩
    exact ⟨A+B, add_mem hA hB, ha.add hb, rfl⟩
  smul_mem' := by
    rintro r _ ⟨A,hA,ha,rfl⟩
    refine ⟨(r : ℂ) • A, M.toStarSubalgebra.smul_mem hA _, ?_, ?_⟩
    · rw [IsSelfAdjoint, star_smul, ha.star_eq]
      simp
    · rw [smul_apply, Complex.coe_smul]

/-- The associated closed real subspace. -/
def localSpace (M : VonNeumannAlgebra E) (Ω : E) : ClosedSubmodule ℝ E :=
  ⟨(realOrbit M Ω).topologicalClosure, isClosed_closure⟩

variable {M : VonNeumannAlgebra E} {Ω : E} {A : E →L[ℂ] E}

theorem selfAdjoint_mem (hA : A ∈ M) (ha : IsSelfAdjoint A) (Ω : E) :
    A Ω ∈ localSpace M Ω :=
  subset_closure (show A Ω ∈ (realOrbit M Ω : Set E) from ⟨A, hA, ha, rfl⟩)

theorem vacuum_mem (M : VonNeumannAlgebra E) (Ω : E) : Ω ∈ localSpace M Ω :=
  selfAdjoint_mem (one_mem M) (IsSelfAdjoint.one _) Ω

theorem localSpace_mono {N : VonNeumannAlgebra E} (h : M ≤ N) (Ω : E) :
    localSpace M Ω ≤ localSpace N Ω := by
  apply closure_mono
  rintro x ⟨A,hA,ha,rfl⟩
  exact ⟨A, h hA, ha, rfl⟩

theorem split_vacuum (hA : A ∈ M) (Ω : E) :
    A Ω + star A Ω ∈ localSpace M Ω ∧ A Ω - star A Ω ∈ (localSpace M Ω).mulI := by
  constructor
  · exact selfAdjoint_mem (add_mem hA (star_mem hA))
      (by rw [IsSelfAdjoint, star_add, star_star, add_comm]) Ω
  · have hm : -I • (A - star A) ∈ M := M.toStarSubalgebra.smul_mem (sub_mem hA (star_mem hA)) _
    have hs : IsSelfAdjoint (-I • (A - star A)) := by
      rw [IsSelfAdjoint, star_smul, star_neg, star_sub, star_star, ← neg_sub A, neg_smul]
      simp
      rw [← neg_sub A, smul_neg]
    have hu := mulI_mem (selfAdjoint_mem hm hs Ω)
    simpa only [smul_apply, sub_apply, ← mul_smul, mul_neg, Complex.I_mul_I,
      neg_neg, one_smul] using hu

theorem space_cyclic (h : Cyclic M Ω) :
    localSpace M Ω ⊔ (localSpace M Ω).mulI = ⊤ := by
  apply top_unique
  intro x _
  apply closure_minimal _ (localSpace M Ω ⊔ (localSpace M Ω).mulI).isClosed (h x)
  rintro _ ⟨A, rfl⟩
  obtain ⟨hu, hv⟩ := split_vacuum A.property Ω
  let T := localSpace M Ω ⊔ (localSpace M Ω).mulI
  have h₁ : A.val Ω + star A.val Ω ∈ T := (show _ ≤ T from le_sup_left) hu
  have h₂ : A.val Ω - star A.val Ω ∈ T := (show _ ≤ T from le_sup_right) hv
  have ht := T.smul_mem (1/2 : ℝ) (T.add_mem h₁ h₂)
  rw [show (1/2 : ℝ) • ((A.val Ω + star A.val Ω) + (A.val Ω - star A.val Ω)) =
    A.val Ω by module] at ht
  exact ht

private theorem inner_real_of_commute {B : E →L[ℂ] E}
    (hA : A ∈ M) (ha : IsSelfAdjoint A)
    (hB : B ∈ M.commutant) (hb : IsSelfAdjoint B) (Ω : E) : (⟪A Ω, B Ω⟫_ℂ).im = 0 := by
  have he : ⟪A Ω, B Ω⟫_ℂ = ⟪B Ω, A Ω⟫_ℂ := by
    rw [(ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ha).apply_clm,
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hb).apply_clm,
      ← mul_apply_eq_comp, ← mul_apply_eq_comp, VonNeumannAlgebra.mem_commutant_iff.mp hB A hA]
  have hm := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) (A Ω) (B Ω))
  rw [← he, Complex.conj_im] at hm
  linarith

/-- Passing to the commutant reverses localization in the real
symplectic sense, with no assumption of modular duality. -/
theorem commutant_le (M : VonNeumannAlgebra E) (Ω : E) :
    localSpace M.commutant Ω ≤ (localSpace M Ω).symplComp := by
  intro y hy
  apply mem_symplComp_iff.mpr
  intro x hx
  have hc : IsClosed {u : E | (⟪u, y⟫_ℂ).im = 0} := isClosed_eq (by fun_prop) continuous_const
  refine closure_minimal ?_ hc hx
  rintro _ ⟨A,hA,ha,rfl⟩
  have hc' : IsClosed {v : E | (⟪A Ω, v⟫_ℂ).im = 0} := isClosed_eq (by fun_prop) continuous_const
  refine closure_minimal ?_ hc' hy
  rintro _ ⟨B,hB,hb,rfl⟩
  exact inner_real_of_commute hA ha hB hb Ω

theorem space_separating (h : Cyclic M.commutant Ω) :
    localSpace M Ω ⊓ (localSpace M Ω).mulI = ⊥ := by
  have hsub : localSpace M Ω ≤ (localSpace M.commutant Ω).symplComp := by
    simpa only [VonNeumannAlgebra.commutant_commutant] using commutant_le M.commutant Ω
  have hsub' : (localSpace M Ω).mulI ≤ (localSpace M.commutant Ω).mulI.symplComp := by
    rw [← mulI_symplComp]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_mulI_iff.mp hx
    exact mulI_mem (hsub hy)
  apply bot_unique
  refine (inf_le_inf hsub hsub').trans ?_
  rw [← symplComp_sup, space_cyclic h]
  intro x hx
  rw [mem_bot]
  have hi := mem_symplComp_iff.mp hx (I • x) (by trivial)
  simp only [inner_smul_left, Complex.conj_I, neg_mul, Complex.neg_im, Complex.I_mul_im,
    neg_eq_zero] at hi
  exact inner_self_eq_zero.mp (by exact Complex.ext hi (inner_self_im (𝕜 := ℂ) x))

/-- The standard subspace of a cyclic and separating vacuum. -/
def standard (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) : StandardSubspace E where
  toClosedSubmodule := localSpace M Ω
  IsSeparating := space_separating h'
  IsCyclic := space_cyclic h

theorem local_graph (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (hA : A ∈ M) :
    Graph (standard h h') (A Ω) (star A Ω) := split_vacuum hA Ω

theorem commutant_graph (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (hA : A ∈ M.commutant) :
    Graph (standard h h').symplComp (A Ω) (star A Ω) := by
  obtain ⟨hu, hv⟩ := split_vacuum hA Ω
  obtain ⟨y, hy, he⟩ := mem_mulI_iff.mp hv
  exact ⟨commutant_le M Ω hu, mem_mulI_iff.mpr ⟨y, commutant_le M Ω hy, he⟩⟩

end UniqueCFT.Modular
end
