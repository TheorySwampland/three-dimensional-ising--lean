module

public import UniqueCFT.Analysis.Modular.Borchers.Amplitude
public import UniqueCFT.Analysis.Modular.Borchers.Total

/-!
# Covariance across a punctured modular strip

Two one-sided inclusions are sufficient. All real parameters away
from the missing boundary value are recovered from the single upper
edge operator at imaginary time π.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Complex
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

namespace Borchers

open scoped Real

variable {S : StandardSubspace E} {V : ℂ → E →L[ℂ] E} {x y : E}

theorem amplitude_base (S : StandardSubspace E) (V : ℂ → E →L[ℂ] E) (x y : E) (t : ℝ) :
    amplitude S V x y t = ⟪polar S (orbit S t x), V t (orbit S t y)⟫_ℂ := rfl

theorem amplitude_reflect (hx : x ∈ S.toClosedSubmodule) (hy : y ∈ S.toClosedSubmodule)
    (V : ℂ → E →L[ℂ] E) (t : ℝ) :
    conj (amplitude S V x y (t + π * I)) =
      ⟪polar S (orbit S t x), reflect S (V (t + π * I)) (orbit S t y)⟫_ℂ := by
  rw [amplitude, orbit_top_real S t hx, orbit_top_real S t hy, polar_twice, inner_reflect]

theorem amplitude_reference (hs : Sides S V) (hx : x ∈ S.toClosedSubmodule)
    (hy : y ∈ S.toClosedSubmodule) :
    amplitude S V x y (π * I) =
      ⟪polar S (zeroOperator S x), reflect S (V (π * I)) (zeroOperator S y)⟫_ℂ := by
  have hr := amplitude_reflect hx hy V 0
  have hi := hs.upper_real hx hy 0
  rw [ofReal_zero, zero_add] at hi
  rw [orbit_base, orbit_base, motion_zero, motion_zero, ofReal_zero, zero_add] at hr
  rw [← hr]
  exact Complex.ext rfl (by rw [conj_im, hi, neg_zero])

namespace Family

variable (h : Family V punctured)
include h

theorem intertwine (hs : Sides S V) (t : ℝ) (ht : t ≠ 0) (x : E) :
    V t (motion S t x) = motion S t (reflect S (V (π * I)) x) ∧
    reflect S (V (t + π * I)) (motion S t x) =
      motion S t (reflect S (V (π * I)) x) := by
  constructor
  · refine intertwine_of_test S _ _ t (fun u hu v hv => ?_) x
    exact (h.amplitude_constant hs hu hv t ht).1.trans (amplitude_reference hs hu hv)
  · refine intertwine_of_test S _ _ t (fun u hu v hv => ?_) x
    rw [← amplitude_reflect hu hv, (h.amplitude_constant hs hu hv t ht).2]
    have hi := hs.upper_real hu hv 0
    rw [ofReal_zero, zero_add] at hi
    refine Eq.trans ?_ (amplitude_reference hs hu hv)
    exact Complex.ext rfl (by rw [conj_im, hi, neg_zero])

/-- A bounded strip family which preserves the real subspace below
and the symplectic complement above is a single modular orbit. -/
theorem half_sided (S : StandardSubspace E)
    (hl : ∀ t : ℝ, t ≠ 0 → ∀ x ∈ S.toClosedSubmodule, V t x ∈ S.toClosedSubmodule)
    (hu : ∀ t : ℝ, ∀ x ∈ S.toClosedSubmodule.symplComp,
      V (t + π * I) x ∈ S.toClosedSubmodule.symplComp)
    (t : ℝ) (ht : t ≠ 0) (x : E) :
    V t (motion S t x) = motion S t (polar S (V (π * I) (polar S x))) ∧
    V (t + π * I) (motion S t x) = motion S t (V (π * I) x) := by
  have hs : Sides S V := ⟨hl,hu⟩
  refine ⟨(h.intertwine hs t ht x).1, (polar S).injective ?_⟩
  have he := (h.intertwine hs t ht (polar S x)).2
  rw [reflect_apply, reflect_apply, polar_motion, polar_twice] at he
  rw [polar_motion S t (V _ x)]
  exact he

end Family
end Borchers

end UniqueCFT.Modular
end
