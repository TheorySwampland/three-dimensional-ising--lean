module

public import UniqueCFT.Analysis.Modular.Borchers.Orbit
public import UniqueCFT.Analysis.Modular.Periodic.Puncture
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Modular matrix coefficients with real boundary values

Inserting the polar conjugation in the first variable makes the form
complex bilinear. On real vectors it exchanges the real subspace and
its symplectic complement at the opposite boundary.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Complex
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

namespace Borchers

open scoped Real

variable (S : StandardSubspace E)

/-- The complex bilinear form obtained from modular conjugation. -/
def pairing : E →L[ℂ] E →L[ℂ] ℂ :=
  (innerSL ℂ).comp (polar S).toContinuousLinearMap

/-- The coefficient tested against two complex modular orbits. -/
def amplitude (V : ℂ → E →L[ℂ] E) (x y : E) (z : ℂ) : ℂ :=
  ⟪polar S (orbit S z x), V z (orbit S z y)⟫_ℂ

/-- The two edges impose opposite half-sided inclusions. -/
structure Sides (V : ℂ → E →L[ℂ] E) : Prop where
  lower : ∀ t : ℝ, t ≠ 0 → ∀ x ∈ S.toClosedSubmodule, V t x ∈ S.toClosedSubmodule
  upper : ∀ t : ℝ, ∀ x ∈ S.toClosedSubmodule.symplComp,
    V (t + π * I) x ∈ S.toClosedSubmodule.symplComp

variable {S} {V : ℂ → E →L[ℂ] E} {x y : E}

theorem Sides.lower_real (h : Sides S V) (hx : x ∈ S.toClosedSubmodule)
    (hy : y ∈ S.toClosedSubmodule) (t : ℝ) (ht : t ≠ 0) :
    (amplitude S V x y t).im = 0 := by
  rw [amplitude, ← inner_conj_symm, Complex.conj_im]
  have hx' := polar_mem (S := S) (orbit_mem S t hx)
  rw [ClosedSubmodule.mem_symplComp_iff.mp hx' _ (h.lower t ht _ (orbit_mem S t hy)), neg_zero]

theorem Sides.upper_real (h : Sides S V) (hx : x ∈ S.toClosedSubmodule)
    (hy : y ∈ S.toClosedSubmodule) (t : ℝ) :
    (amplitude S V x y (t + π * I)).im = 0 := by
  rw [amplitude, orbit_top_real S t hx, orbit_top_real S t hy, polar_twice]
  exact ClosedSubmodule.mem_symplComp_iff.mp
    (h.upper t _ (polar_mem (S := S) (orbit_mem S t hy))) _ (orbit_mem S t hx)

namespace Family

variable (h : Family V punctured)

include h

theorem amplitude_hol (S : StandardSubspace E) (x y : E) :
    DifferentiableOn ℂ (amplitude S V x y) interior :=
  ((pairing S).differentiable.comp (orbit_differentiable S x)).differentiableOn.clm_apply
    (h.differentiable_apply interior_le (orbit_differentiable S y).differentiableOn)

theorem amplitude_cont (S : StandardSubspace E) (x y : E) :
    ContinuousOn (amplitude S V x y) punctured :=
  ((pairing S).continuous.comp (orbit_differentiable S x).continuous).continuousOn.clm_apply
    (h.continuous_apply (orbit_differentiable S y).continuous.continuousOn)

theorem amplitude_bound (S : StandardSubspace E) (x y : E) :
    ∃ C : ℝ, ∀ z ∈ punctured, ‖amplitude S V x y z‖ ≤ C := by
  obtain ⟨A,hA,ha⟩ := orbit_bound S x
  obtain ⟨B,_,hb⟩ := orbit_bound S y
  refine ⟨A * B, fun z hz => (norm_inner_le_norm _ _).trans ?_⟩
  rw [(polar S).norm_map]
  exact mul_le_mul (ha z (punctured_le hz))
    ((h.bound z hz _).trans (hb z (punctured_le hz))) (norm_nonneg _) hA

/-- The puncture on the lower boundary does not affect rigidity. -/
theorem amplitude_constant (hs : Sides S V) (hx : x ∈ S.toClosedSubmodule)
    (hy : y ∈ S.toClosedSubmodule) (t : ℝ) (ht : t ≠ 0) :
    amplitude S V x y t = amplitude S V x y (π * I) ∧
    amplitude S V x y (t + π * I) = amplitude S V x y (π * I) := by
  obtain ⟨C,hb⟩ := h.amplitude_bound S x y
  exact strip_real_constant (h.amplitude_hol S x y) (h.amplitude_cont S x y)
    (C := C) (fun z hl hr hn => hb z ⟨hl,hr,hn⟩) (hs.lower_real hx hy)
    (hs.upper_real hx hy) t ht

end Family
end Borchers

end UniqueCFT.Modular
end
