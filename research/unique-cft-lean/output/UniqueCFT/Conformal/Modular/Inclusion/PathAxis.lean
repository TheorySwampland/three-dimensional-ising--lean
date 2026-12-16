module

public import UniqueCFT.Conformal.Modular.Inclusion.Axis
public import UniqueCFT.Conformal.Modular.Inclusion.Path

/-! The analytic extension applies to any path between the same two
standard algebras, by uniqueness of the normalized dilation relation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Inclusion

open Geometry.Wedge

open Diamond.Domain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Ω : E} {M N : VonNeumannAlgebra E} {U : Flow (Motion E)}
    (h : StandardAt M Ω) (k : StandardAt N Ω) (hin : N ≤ M)
    (hs : ∀ t : ℝ, 0 ≤ t → conjugate (boostAt Ω M (Real.exp t)) N ≤ N)
    (p : Geometry.Wedge.Path (canonical Ω) M N U)

include hin in
theorem real_inclusion :
    (standard k.1 k.2).toClosedSubmodule ≤
      (standard h.1 h.2).toClosedSubmodule := localSpace_mono hin Ω

include p in
theorem path_eq_shift :
    U = shift (real_inclusion h k hin) (h.halfSided k hs) := by
  apply p.unique
  refine ⟨shift_vacuum _ _ (fun t => unitary_vacuum h.1 h.2 t)
    (fun t => unitary_vacuum k.1 k.2 t), ?_, ?_⟩
  · exact move_of_ratio h.1 h.2 k.1 k.2 hin (shift_ratio _ _) (shift_polar _ _)
  · intro r hr t
    rw [h.realized.boost r hr]
    exact shift_scale _ _ hr t

/-- Positive-energy axis for any realization of a half-sided path. -/
def pathAxis (h : StandardAt M Ω) (k : StandardAt N Ω) (hin : N ≤ M)
    (hs : ∀ t : ℝ, 0 ≤ t → conjugate (boostAt Ω M (Real.exp t)) N ≤ N)
    (_p : Geometry.Wedge.Path (canonical Ω) M N U) : TubeAxis E :=
  shiftAxis (real_inclusion h k hin) (h.halfSided k hs)

theorem pathAxis_real (t : ℝ) (x : E) :
    (pathAxis h k hin hs p).act t x = U t x := by
  rw [pathAxis, shiftAxis_real, ← path_eq_shift h k hin hs p]

end UniqueCFT.Modular.Inclusion
end
