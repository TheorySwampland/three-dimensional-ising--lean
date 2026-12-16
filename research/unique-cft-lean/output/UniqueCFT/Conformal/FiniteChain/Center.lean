module

public import UniqueCFT.Conformal.Modular.Tomita
public import UniqueCFT.Entropy.WordTransport
public import UniqueCFT.Entropy.WordRay
import Mathlib.Tactic.Module

/-! The finite matrix units in the centralizer of the state are fixed by
the modular automorphism. This only uses cyclicity on the two sides. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain

open Complex ClosedSubmodule UniqueCFT.Modular Geometry.Wedge
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {A B : H →L[ℂ] H}

/-- Centrality is a statement about the vector functional on the
specified algebra. -/
def Central (M : VonNeumannAlgebra H) (Ω : H) (A : H →L[ℂ] H) : Prop :=
  ∀ X ∈ M, expect Ω (A*X) = expect Ω (X*A)

theorem Central.adjoint (ha : Central M Ω A) : Central M Ω (star A) := by
  intro X hX
  have h := congrArg star (ha (star X) (star_mem hX))
  rwa [← expect_star, ← expect_star, star_mul, star_mul, star_star, eq_comm] at h

private theorem Central.symplectic (ha : Central M Ω A) (hs : IsSelfAdjoint A) :
    A Ω ∈ (localSpace M Ω).symplComp := by
  apply mem_symplComp_iff.mpr
  intro x hx
  refine closure_minimal ?_ (isClosed_eq (show Continuous (fun x => (⟪x, A Ω⟫_ℂ).im)
    by fun_prop) continuous_const) hx
  rintro _ ⟨X,hX,hx,rfl⟩
  change (⟪X Ω, A Ω⟫_ℂ).im = 0
  have he : star (⟪X Ω, A Ω⟫_ℂ) = ⟪X Ω, A Ω⟫_ℂ := by
    rw [← expect_star_mul, ← expect_star, star_mul, star_star, hs.star_eq, hx.star_eq, ha X hX]
  have hi := congrArg Complex.im he
  change (starRingEnd ℂ _).im = _ at hi
  rw [Complex.conj_im] at hi
  exact neg_eq_self.mp hi

variable (h : UniqueCFT.Modular.Cyclic M Ω) (h' : UniqueCFT.Modular.Cyclic M.commutant Ω)

/-- The concrete action on a bounded operator. -/
def flow (h : UniqueCFT.Modular.Cyclic M Ω) (h' : UniqueCFT.Modular.Cyclic M.commutant Ω)
    (t : ℝ) := (unitary (standard h h') t).conjStarAlgEquiv

theorem flow_mem (ha : A ∈ M) (t : ℝ) : flow h h' t A ∈ M := by
  have hm : flow h h' t A ∈ conjugate (unitary (standard h h') t) M := by
    rw [mem_conjugate]
    exact ((unitary (standard h h') t).conjStarAlgEquiv.symm_apply_apply A).symm ▸ ha
  rwa [automorphism h h'] at hm

theorem flow_apply (A : H →L[ℂ] H) (t : ℝ) :
    flow h h' t A Ω = motion (standard h h') t (A Ω) := by
  change motion (standard h h') t (A (unitary (standard h h') (-t) Ω)) = _
  rw [unitary_vacuum h h']

private theorem flow_fixed_self (ha : A ∈ M) (hs : IsSelfAdjoint A)
    (hc : Central M Ω A) (t : ℝ) : flow h h' t A = A := by
  have hv : flow h h' t A Ω = A Ω := by
    rw [flow_apply h h']
    exact motion_vacuum (S := standard h h') (selfAdjoint_mem ha hs Ω) (hc.symplectic hs) t
  apply Algebra.Cyclic.ext (X := M.commutant) h'
  · rw [VonNeumannAlgebra.commutant_commutant]
    exact flow_mem h h' ha t
  · rwa [VonNeumannAlgebra.commutant_commutant]
  · intro _ _
    rw [hv]

theorem flow_fixed (ha : A ∈ M) (hc : Central M Ω A) (t : ℝ) :
    flow h h' t A = A := by
  have hp : Central M Ω (A + star A) := by
    intro X hX
    rw [add_mul, mul_add, map_add, map_add, hc X hX, hc.adjoint X hX]
  have hm : Central M Ω (I • (A - star A)) := by
    intro X hX
    rw [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, map_smul, map_smul,
      map_sub, map_sub, hc X hX, hc.adjoint X hX]
  have he := flow_fixed_self h h' (add_mem ha (star_mem ha))
    (by rw [IsSelfAdjoint, star_add, star_star, add_comm]) hp t
  have he' := flow_fixed_self h h' (M.toStarSubalgebra.smul_mem (sub_mem ha (star_mem ha)) I)
    (by rw [IsSelfAdjoint, star_smul, star_sub, star_star]
        change (starRingEnd ℂ) I • (star A - A) = _
        rw [Complex.conj_I, neg_smul, ← smul_neg, neg_sub]) hm t
  rw [map_add] at he
  rw [map_smul, map_sub] at he'
  have hu := smul_right_injective _ Complex.I_ne_zero he'
  calc
    _ = (1/2 : ℂ) • ((flow h h' t A + flow h h' t (star A)) +
        (flow h h' t A - flow h h' t (star A))) := by module
    _ = _ := by rw [he, hu]; module

end UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain
end
