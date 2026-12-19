module

public import StressTensor.IsingIII.Generation.Lift.Commutation
public import StressTensor.IsingIII.Generation.Modular.Main
import UniqueCFT.Analysis.Modular.Realization
import UniqueCFT.Entropy.WordTransport
import Mathlib.Analysis.InnerProductSpace.Abs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! An operator compressed to the vacuum orbit of a modular-invariant
subalgebra lifts to that subalgebra without increasing its norm. The
commutant estimate is proved on the original Hilbert space. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Lift

open UniqueCFT.Modular
open UniqueCFT.Geometry.Wedge (conjugate)
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M N : VonNeumannAlgebra E} {Ω : E} {P A D : E →L[ℂ] E}

/-- The absolute value of the right test composed with the projection
commutes with the compressed operator, giving the sharp vacuum estimate. -/
theorem vacuum_bound (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (hn : N ≤ M)
    (hp : P = (complexOrbit N Ω).topologicalClosure.starProjection)
    (hr : ∀ x ∈ localSpace M Ω, P x ∈ localSpace N Ω)
    (ha : A ∈ M) (hd : D ∈ N.commutant) :
    ‖D (P (A Ω))‖ ≤ ‖A‖ * ‖D Ω‖ := by
  have hs : star P = P := by rw [hp]; exact (isSelfAdjoint_starProjection _).star_eq
  have hc : Commute (star (D * P) * (D * P)) (P * A * P) := by
    simpa only [star_mul, hs, mul_assoc] using
      compressed_commute h h' hn hp hr ha (mul_mem (star_mem hd) hd)
        (IsSelfAdjoint.star_mul_self D)
  have hu : Commute (D * P).abs (P * A * P) := by
    rw [ContinuousLinearMap.abs_eq_cfcAbs]
    exact hc.cfcₙ_nnreal NNReal.sqrt
  have he (x : E) : (D * P).abs ((P * A * P) x) = (P * A * P) ((D * P).abs x) :=
    DFunLike.congr_fun hu.eq x
  have hle (x : E) : ‖P x‖ ≤ ‖x‖ := by
    rw [hp]
    exact Submodule.norm_starProjection_apply_le _ _
  calc
    ‖D (P (A Ω))‖ = ‖(D * P) ((P * A * P) Ω)‖ := by
      change _ = ‖D (P (P (A (P Ω))))‖
      rw [projection_vacuum hp, projection_idem hp]
    _ = ‖(P * A * P) ((D * P).abs Ω)‖ := by
      rw [← ContinuousLinearMap.norm_abs_apply (D * P), he]
    _ ≤ ‖A‖ * ‖(D * P).abs Ω‖ := by
      change ‖P (A (P ((D * P).abs Ω)))‖ ≤ _
      exact (hle _).trans ((A.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hle _) (norm_nonneg _)))
    _ = ‖A‖ * ‖D Ω‖ := by
      rw [ContinuousLinearMap.norm_abs_apply, mul_apply_eq_comp, projection_vacuum hp]

/-- Real-space compatibility suffices to lift every compression. -/
theorem compression (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (hn : N ≤ M)
    (hp : P = (complexOrbit N Ω).topologicalClosure.starProjection)
    (hr : ∀ x ∈ localSpace M Ω, P x ∈ localSpace N Ω) :
    ∀ A ∈ M, ∃ B ∈ N, ‖B‖ ≤ ‖A‖ ∧ B * P = P * B ∧ ∀ x, B (P x) = P (A (P x)) := by
  intro A ha
  have hc : Cyclic N.commutant Ω :=
    UniqueCFT.Entropy.PulseWord.Algebra.Cyclic.mono (Ω := Ω) h'
      (UniqueCFT.Entropy.PulseWord.Algebra.anti hn)
  obtain ⟨B,hb,hbnd,he⟩ := realize hc (norm_nonneg A)
    (fun _ hd => vacuum_bound h h' hn hp hr ha hd)
  exact ⟨B,hb,hbnd,VonNeumannAlgebra.mem_commutant_iff.mp (projection_mem hp) B hb,
    agreement h h' hn hp hr ha hb he⟩

/-- The subalgebra need not act cyclically on the ambient Hilbert space. -/
theorem compression_of_invariant (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (hn : N ≤ M)
    (hinv : ∀ t : ℝ, conjugate (UniqueCFT.Modular.unitary (standard h h') t) N ≤ N)
    (hp : P = (complexOrbit N Ω).topologicalClosure.starProjection) :
    ∀ A ∈ M, ∃ B ∈ N, ‖B‖ ≤ ‖A‖ ∧ B * P = P * B ∧ ∀ x, B (P x) = P (A (P x)) :=
  compression h h' hn hp (StressTensor.IsingIII.Generation.Modular.project_local h h' hn hinv hp)

end StressTensor.IsingIII.Generation.Lift
end
