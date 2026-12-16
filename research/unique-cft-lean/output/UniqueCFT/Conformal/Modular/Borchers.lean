module

public import UniqueCFT.Analysis.Modular.Borchers.Positive
public import UniqueCFT.Conformal.Modular.Covariance
public import UniqueCFT.Conformal.Domain.Tube
public import UniqueCFT.Geometry.Wedge.Flow

/-!
# Borchers relations for a concrete algebra

A future translation whose continuation is a contraction in the upper
half-plane and whose positive semigroup maps the algebra into itself
is rescaled by the modular group. The modular conjugation reverses it.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Complex
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Geometry.Wedge Diamond.Domain

variable {M : VonNeumannAlgebra E} {Ω : E} {U : Flow (Motion E)} {T : TubeAxis E}

/-- A tube-axis continuation of a unitary flow automatically has
the correct adjoint boundary value. -/
theorem positive_of_tube (ht : ∀ s : ℝ, ∀ x, T.act s x = U s x) :
    Borchers.Positive T.act where
  hol x := (T.upper x).hol
  cont x := (T.upper x).cont
  contract _ hz x := T.contract hz x
  adjoint t := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right, ht, ← ofReal_neg, ht, U.neg]
    change ⟪U t y, x⟫_ℂ = ⟪y, (U t).symm x⟫_ℂ
    rw [← (U t).inner_map_map y ((U t).symm x), (U t).apply_symm_apply]

variable (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (ht : ∀ s : ℝ, ∀ x, T.act s x = U s x) (hv : ∀ t, U t Ω = Ω)
    (hi : ∀ t, 0 ≤ t → conjugate (U t) M ≤ M)

include ht hv hi

theorem translation_mem (t : ℝ) (hpos : 0 ≤ t) (x : E) (hx : x ∈ localSpace M Ω) :
    T.act t x ∈ localSpace M Ω := by
  have hc := (localSpace_covariant (U t) M Ω x).mp hx
  rw [hv] at hc
  rw [ht]
  exact localSpace_mono (hi t hpos) _ hc

theorem borchers_scale {r : ℝ} (hr : 0 < r) (t : ℝ) :
    unitary (standard h h') (Real.log r) * U t =
      U (r*t) * unitary (standard h h') (Real.log r) := by
  apply LinearIsometryEquiv.ext
  intro x
  have he := (positive_of_tube ht).scale (S := standard h h') (translation_mem ht hv hi) hr t x
  rw [ht, ht] at he
  exact he

theorem borchers_reflection (t : ℝ) (x : E) :
    polar (standard h h') (U t x) = U (-t) (polar (standard h h') x) := by
  have he := (positive_of_tube ht).reflection (S := standard h h') (translation_mem ht hv hi) t x
  rwa [ht, ← ofReal_neg, ht] at he

end UniqueCFT.Modular
end
