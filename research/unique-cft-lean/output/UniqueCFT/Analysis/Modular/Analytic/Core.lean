module

public import UniqueCFT.Analysis.Modular.Analytic.Dense
public import UniqueCFT.Analysis.Modular.Analytic.Zero
public import UniqueCFT.Analysis.Modular.Analytic.Criterion

/-! Smooth modular vacuum vectors from Gaussian smoothing of the
self-adjoint operator orbit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem zeroOperator_injective (S : StandardSubspace E) :
    Function.Injective (zeroOperator S) :=
  cfc_injective_of_interior S continuous_zeroWave (fun _ hs ht => (zeroWave_pos hs ht).ne')

theorem zeroOperator_mem (S : StandardSubspace E) {x : E} (hx : x ∈ S.toClosedSubmodule) :
    zeroOperator S x ∈ S.toClosedSubmodule :=
  cfc_mem_of_reflect S continuous_zeroWave zeroWave_reflect hx

/-- Every local real vector is a limit of the smooth vacuum orbit
values, even though the multiplier vanishes at both endpoints. -/
theorem smoothCore_of_wave {M : VonNeumannAlgebra E} {Ω : E}
    (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (hF : ∀ A ∈ M, IsSelfAdjoint A →
      ∃ F, SmoothFamily h h' F ∧ F 0 Ω = zeroOperator (standard h h') (A Ω)) :
    SmoothCore h h' :=
  smoothCore_of_selfAdjoint (zeroOperator (standard h h')) (zeroOperator_selfAdjoint _)
    (zeroOperator_injective _) (fun _ hx => zeroOperator_mem (standard h h') hx) hF

end UniqueCFT.Modular
end
