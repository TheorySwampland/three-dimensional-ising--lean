module

public import UniqueCFT.Conformal.Pressure.Orbit.Coordinate
public import UniqueCFT.Conformal.Pressure.Orbit.Diagonal

/-! The physical cocycle relation follows by moving one matrix unit
past the modular translate of the opposite matrix unit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Orbit

open PulseWord.Algebra PulseWord.Algebra.Amplification PulseWord.Algebra.FiniteChain
open UniqueCFT.Modular
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H}

private theorem cross (h : UniqueCFT.Modular.Cyclic M Ω)
    (h' : UniqueCFT.Modular.Cyclic M.commutant Ω)
    {A B : H →L[ℂ] H} (ha : A ∈ M) (hb : B ∈ M.commutant) (t : ℝ) :
    UniqueCFT.Modular.motion (standard h h') t
      (B (UniqueCFT.Modular.motion (standard h h') (-t) (A Ω))) =
    A (UniqueCFT.Modular.motion (standard h h') t (B Ω)) := by
  rw [← flow_apply h h' A, ← mul_apply_eq_comp,
    ← VonNeumannAlgebra.mem_commutant_iff.mp hb _ (flow_mem h h' ha (-t)), mul_apply_eq_comp]
  change UniqueCFT.Modular.motion (standard h h') t
    (UniqueCFT.Modular.motion (standard h h') (-t)
      (A (UniqueCFT.Modular.motion (standard h h') (- -t) (B Ω)))) = _
  rw [← motion_add, add_neg_cancel, motion_zero, neg_neg]

/-- The same vacuum motion intertwines the two relative motions on
the whole real axis. Both matrix units were compressed from the original
space, with no faithfulness assumption on the second vector. -/
theorem cocycle (h : UniqueCFT.Modular.Cyclic M Ω)
    (h' : UniqueCFT.Modular.Cyclic M.commutant Ω) (ψ : H) (t : ℝ) :
    UniqueCFT.Modular.motion (standard h h') t
      (project M Ω ψ 0 1 (UniqueCFT.Modular.motion (S M Ω ψ) (-t) (x M Ω ψ))) =
    project M Ω ψ 1 0 (UniqueCFT.Modular.motion (S M Ω ψ).symplComp (-t) (y M Ω ψ)) := by
  rw [← project_R h h', ← project_motion h h', motion_complement, neg_neg,
    ← project_T h h']
  exact congrArg (project M Ω ψ 0 0) (cross (corner M Ω ψ).cyclic
    (corner M Ω ψ).dual (T_mem M Ω ψ) (R_mem M Ω ψ) t)

end UniqueCFT.Entropy.Pressure.Orbit
end

