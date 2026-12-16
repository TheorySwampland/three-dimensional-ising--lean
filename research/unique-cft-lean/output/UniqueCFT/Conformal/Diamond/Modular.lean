module

public import UniqueCFT.Conformal.Diamond.Commutator
import Mathlib.Analysis.Calculus.Deriv.Add

/-! A commutant orbit produces the weak bracket on its differentiable
vectors. The bounded operators are used only on vacuum vectors and on
the orbit of the field applied to the vacuum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The part of modular dynamics used in weak differentiation. The
generator J is skew and is evaluated only where its orbit has the
specified derivative. No domain preservation by a field is postulated. -/
structure ModularAction (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  Ω : E
  V : ℝ → E →L[ℝ] E
  J : E → E
  commutant : Set (E →L[ℝ] E)
  at_zero : ∀ ξ, V 0 ξ = ξ
  vacuum : ∀ t, V t Ω = Ω
  isometry : ∀ t x y, ⟪V t x, V t y⟫_ℂ = ⟪x, y⟫_ℂ
  continuous : Continuous (fun p : ℝ × E => V p.1 p.2)
  stable : ∀ Y ∈ commutant, ∀ t : ℝ, (V (-t)).comp (Y.comp (V t)) ∈ commutant

namespace ModularAction

variable (M : ModularAction E)

/-- Membership in the domain of the skew generator. -/
def DifferentiableVector (ξ : E) : Prop :=
  HasDerivAt (fun t => M.V t ξ) (M.J ξ) 0

/-- Vectors from bounded commutant operators on which the generator
is defined. Additional energy regularity may be imposed separately. -/
def Core (ξ : E) : Prop :=
  M.DifferentiableVector ξ ∧ ∃ Y ∈ M.commutant, Y M.Ω = ξ

/-- The field is required to commute only on the vacuum. -/
def Commutes (A : E → E) : Prop :=
  ∀ Y ∈ M.commutant, A (Y M.Ω) = Y (A M.Ω)

/-- Symmetry on pairs of bounded commutant vacuum vectors. -/
def Symmetric (A : E → E) : Prop :=
  ∀ X ∈ M.commutant, ∀ Y ∈ M.commutant, ⟪X M.Ω, A (Y M.Ω)⟫_ℂ = ⟪A (X M.Ω), Y M.Ω⟫_ℂ

variable {M} {A B : E → E} {η ξ : E}

theorem DifferentiableVector.reverse (h : M.DifferentiableVector ξ) :
    HasDerivAt (fun t => M.V (-t) ξ) (-M.J ξ) 0 := by
  have hv : HasDerivAt (fun t => M.V t ξ) (M.J ξ) (-(0 : ℝ)) := by rw [neg_zero]; exact h
  simpa only [Function.comp_def, neg_smul, one_smul] using
    hv.scomp (0 : ℝ) (HasDerivAt.neg (hasDerivAt_id' (0 : ℝ)))

/-- Weak differentiation of a local field against the commutant.
Vacuum differentiation is the only input involving the varied field
and the modular flow together. -/
theorem weakBracket (ha : M.Commutes A) (hb : M.Commutes B) (hs : M.Symmetric A)
    (hd : HasDerivAt (fun t => M.V t (A M.Ω)) (B M.Ω) 0)
    (hη : M.Core η) (hξ : M.Core ξ) :
    WeakBracket M.J A B η ξ := by
  obtain ⟨hη, X, hx, rfl⟩ := hη
  obtain ⟨hξ, Y, hy, rfl⟩ := hξ
  let w := fun t : ℝ => M.V (-t) (Y (M.V t (A M.Ω)))
  have hw : Continuous w := M.continuous.comp
    (continuous_neg.prodMk (Y.continuous.comp
      (M.continuous.comp (continuous_id.prodMk continuous_const))))
  have hw₀ : w 0 = A (Y M.Ω) := by simp only [w, neg_zero, M.at_zero, ha Y hy]
  refine weakBracket_of_orbit hη.reverse hξ.reverse (by simp only [neg_zero, M.at_zero])
    hw₀ hw.continuousAt ?_ hd (hb Y hy).symm ?_
  · refine Eventually.of_forall fun t => ?_
    have ht := M.stable Y hy t
    have h := hs X hx _ ht
    rw [ha _ ht] at h
    simpa only [ContinuousLinearMap.comp_apply, M.vacuum] using h
  · exact Eventually.of_forall fun t => M.isometry (-t) _ _

end ModularAction
end UniqueCFT.Diamond
end
