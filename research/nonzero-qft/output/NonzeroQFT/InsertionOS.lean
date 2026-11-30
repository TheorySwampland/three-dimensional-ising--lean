module

public import NonzeroQFT.InsertionOSLabel
public import NonzeroQFT.InsertionOSPolynomial
public import NonzeroQFT.InsertionOSBump
public import NonzeroQFT.InsertionOSClosure
public import NonzeroQFT.HankelNormal

/-!
# The smeared midpoint field on the polynomial OS space

Equation (A31) gives a symmetric operator on a dense, invariant domain in the
Hilbert space of a selected Ising tangent, for each positive smearing radius below
one eighth of the step. Its powers are finite chains of actual field insertions.
-/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open MeasureTheory OsterwalderSchraderAxiom
open scoped InnerProductSpace

variable {μ : FieldLaw} {i : Fin 3} {t ε : ℝ}

/-- The unit-mass smeared field in (A31), centered at the positive half-step. -/
def smear (D : Datum μ (coordinateFieldMirror i)) (ht : 0 < t)
    (hε : 0 < ε) (hεt : ε < t / 8) : State D →ₗ[ℂ] State D :=
  insertion D (coordinate_isForwardNormal i) ht.le (midpointProbe i ht hε hεt)
    (midpointProbe_reflect i ht hε hεt)

theorem smear_isSymmetric (D : Datum μ (coordinateFieldMirror i)) (ht : 0 < t)
    (hε : 0 < ε) (hεt : ε < t / 8) : (smear D ht hε hεt).IsSymmetric :=
  insertion_symmetric D _ _ _ _

/-- The reflected norm identity (A32) at every positive smearing radius. -/
theorem smear_norm_sq (D : Datum μ (coordinateFieldMirror i)) (ht : 0 < t)
    (hε : 0 < ε) (hεt : ε < t / 8) (P : State D) :
    ‖smear D ht hε hεt P‖ ^ 2 = (⟪P, smear D ht hε hεt (smear D ht hε hεt P)⟫_ℂ).re :=
  insertion_norm_sq D _ _ _ _ P

/-- The squared norm of a smeared word power is the actual reflected `2(N+k)`-point
moment, in chain/endpoint coordinates. -/
theorem smear_pow_word_norm_sq (D : Datum μ (coordinateFieldMirror i)) (ht : 0 < t)
    (hε : 0 < ε) (hεt : ε < t / 8) (u : Word (coordinateFieldMirror i)) (N : ℕ) :
    ‖(smear D ht hε hεt ^ N) (word D u)‖ ^ 2 =
      (∫ ω, ∏ a : Fin (N + u.length) × Fin 2, ω (chainTest (coordinate_isForwardNormal i)
        ht.le (midpointProbe i ht hε hεt) u N a) ∂μ.toMeasure) := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), smear, insertion_pow_word, inner_word,
    ← iterate_insertWord, kernel_iterate_insertWord_eq_integral]
  rfl

/-- The polynomial domain gives the densely defined, closable smeared field in the OS
Hilbert completion. Its action on the core is exactly the original insertion. -/
theorem smear_closable (D : Datum μ (coordinateFieldMirror i)) (ht : 0 < t)
    (hε : 0 < ε) (hεt : ε < t / 8) :
    let T := completionOperator (smear D ht hε hεt)
    Dense (T.domain : Set (Hilbert D)) ∧ T.IsFormalAdjoint T ∧ T.IsClosable :=
  ⟨dense_completionOperator_domain _, completionOperator_isFormalAdjoint (smear_isSymmetric D ht hε hεt),
    completionOperator_isClosable (smear_isSymmetric D ht hε hεt)⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
