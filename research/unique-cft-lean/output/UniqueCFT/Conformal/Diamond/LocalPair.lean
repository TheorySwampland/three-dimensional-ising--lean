module

public import UniqueCFT.Analysis.Modular.Complement
public import UniqueCFT.Analysis.Modular.Core

/-! A matrix-element criterion for simultaneous bounded localization of
a vacuum vector and its adjoint. It uses only the self-adjoint part of
the commutant and avoids any product of closed unbounded operators. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open Filter Complex ClosedSubmodule UniqueCFT.Modular
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω x y : E}

private theorem local_mem (h : Cyclic M.commutant Ω)
    (hx : ∀ B ∈ M.commutant, IsSelfAdjoint B → (⟪B Ω, x⟫_ℂ).im = 0) :
    x ∈ localSpace M Ω := by
  have he := localSpace_commutant h
  rw [VonNeumannAlgebra.commutant_commutant] at he
  rw [he]
  apply mem_symplComp_iff.mpr
  intro z hz
  have hc : IsClosed {v : E | (⟪v, x⟫_ℂ).im = 0} := isClosed_eq (by fun_prop) continuous_const
  refine closure_minimal ?_ hc hz
  rintro _ ⟨B, hB, hs, rfl⟩
  exact hx B hB hs

/-- Weak adjointness on commutant translates of the vacuum places
the two vectors on the Tomita graph. -/
theorem graph_of_local_pair (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (hp : ∀ B ∈ M.commutant, IsSelfAdjoint B → ⟪B Ω, x⟫_ℂ = ⟪y, B Ω⟫_ℂ) :
    Graph (standard h h') x y := by
  constructor
  · apply local_mem h'
    intro B hB hs
    rw [inner_add_right, hp B hB hs, ← inner_conj_symm (𝕜 := ℂ) y (B Ω)]
    simp only [Complex.add_im, Complex.conj_im, neg_add_cancel]
  · apply mem_mulI_iff.mpr
    refine ⟨(-I) • (x-y), local_mem h' ?_, ?_⟩
    · intro B hB hs
      rw [inner_smul_right, inner_sub_right, hp B hB hs, ← inner_conj_symm (𝕜 := ℂ) y (B Ω)]
      simp only [neg_mul, Complex.neg_im, Complex.I_mul_im, Complex.sub_re, Complex.conj_re,
        sub_self, neg_zero]
    · rw [← mul_smul, mul_neg, I_mul_I, neg_neg, one_smul]

/-- Bounded approximants converge in both vacuum components. -/
theorem bounded_of_local_pair (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (hp : ∀ B ∈ M.commutant, IsSelfAdjoint B → ⟪B Ω, x⟫_ℂ = ⟪y, B Ω⟫_ℂ) :
    ∃ A : ℕ → E →L[ℂ] E, (∀ n, A n ∈ M) ∧
      Tendsto (fun n => A n Ω) atTop (𝓝 x) ∧ Tendsto (fun n => star (A n) Ω) atTop (𝓝 y) :=
  graph_approx h h' (graph_of_local_pair h h' hp)

end UniqueCFT.Diamond
end
