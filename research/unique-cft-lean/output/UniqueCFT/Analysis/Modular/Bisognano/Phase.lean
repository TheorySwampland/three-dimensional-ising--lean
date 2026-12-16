module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Bilinear phase for a complex linear change of spacetime coordinates

The imaginary unit is included in the phase. Invertibility is expressed
in the form needed for integration by parts in the physical coordinates.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Bisognano

open Complex MeasureTheory Filter
open scoped ContDiff Topology

/-- An entire family of nondegenerate complex bilinear phases on real
position and momentum coordinates. -/
structure Phase (m : ℕ) where
  angle : ℂ → (Fin m → ℝ) → (Fin m → ℝ) → ℂ
  smooth : ContDiff ℝ ∞ (fun q : ℂ × (Fin m → ℝ) × (Fin m → ℝ) => angle q.1 q.2.1 q.2.2)
  entire : ∀ p x, Differentiable ℂ (fun z => angle z p x)
  position : ∀ z p, ∃ L : (Fin m → ℝ) →L[ℝ] ℂ, ∀ x, angle z p x = L x
  momentum : ∀ z x, ∃ L : (Fin m → ℝ) →L[ℝ] ℂ, ∀ p, angle z p x = L p
  inverse : ∀ i : Fin m, ∃ B : Fin m → ℂ → ℂ, (∀ j, Differentiable ℂ (B j)) ∧
    ∀ z p, (p i : ℂ) = ∑ j, B j z * angle z p (Pi.single j 1)

variable {m : ℕ}

namespace Phase

variable (P : Phase m)

def plane (z : ℂ) (p x : (Fin m → ℝ)) := exp (P.angle z p x)

theorem plane_smooth :
    ContDiff ℝ ∞ (fun q : ℂ × (Fin m → ℝ) × (Fin m → ℝ) => P.plane q.1 q.2.1 q.2.2) :=
  P.smooth.cexp

theorem plane_entire (p x : (Fin m → ℝ)) :
    Differentiable ℂ (fun z => P.plane z p x) := (P.entire p x).cexp

theorem plane_position (z : ℂ) (p : (Fin m → ℝ)) : ContDiff ℝ ∞ (P.plane z p) := by
  obtain ⟨L,hL⟩ := P.position z p
  rw [show P.plane z p = fun x => exp (L x) from funext fun x => by rw [plane,hL]]
  exact L.contDiff.cexp

theorem plane_momentum (z : ℂ) (x : (Fin m → ℝ)) :
    ContDiff ℝ ∞ (fun p => P.plane z p x) := by
  obtain ⟨L,hL⟩ := P.momentum z x
  simp only [plane, hL]
  exact L.contDiff.cexp

theorem angle_expand (z : ℂ) (p x : (Fin m → ℝ)) :
    P.angle z p x = ∑ i, P.angle z p (Pi.single i 1) * (x i : ℂ) := by
  obtain ⟨L,hL⟩ := P.position z p
  have he : ∑ i, x i • (Pi.single i 1 : (Fin m → ℝ)) = x := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [hL]
  conv_lhs => rw [← he, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ← Complex.coe_smul, smul_eq_mul, mul_comm]

theorem plane_dx (z : ℂ) (p x v : (Fin m → ℝ)) :
    fderiv ℝ (P.plane z p) x v = P.plane z p x * P.angle z p v := by
  obtain ⟨L,hL⟩ := P.position z p
  have he : P.plane z p = fun y => exp (L y) := funext fun y => by rw [plane,hL]
  rw [he, (L.hasFDerivAt.cexp).fderiv, hL]
  rfl

theorem plane_dp (z : ℂ) (p x v : (Fin m → ℝ)) :
    fderiv ℝ (fun q => P.plane z q x) p v = P.plane z p x * P.angle z v x := by
  obtain ⟨L,hL⟩ := P.momentum z x
  have he : (fun q => P.plane z q x) = fun q => exp (L q) := funext fun q => by rw [plane,hL]
  rw [he, (L.hasFDerivAt.cexp).fderiv, plane, hL, hL]
  rfl

end Phase

end UniqueCFT.Modular.Bisognano
end
