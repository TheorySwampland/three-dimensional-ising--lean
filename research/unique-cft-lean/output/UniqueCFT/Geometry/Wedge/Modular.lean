module

public import UniqueCFT.Geometry.Wedge.Flow
public import UniqueCFT.Geometry.Wedge.Conjugate
import Mathlib.Tactic.Linarith

/-!
# Exact modular ratios

A motion from M to A has degree one under the boosts of M. If it also
moves B to C, then the two ratios relative to M commute and multiply
to the ratio for C. Only nonpositive ratio parameters are needed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The boost parameter r is positive and multiplicative. In the
application the operator is Δ^(-i log r / (2π)). -/
structure Modular (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  vacuum : H
  boost : VonNeumannAlgebra H → ℝ → Motion H
  covariant : ∀ (M : VonNeumannAlgebra H) (u : Motion H), u vacuum = vacuum →
    ∀ r, 0 < r → boost (conjugate u M) r = u * boost M r * u⁻¹

/-- Properties of the one-parameter group from a half-sided inclusion
that survive a constant translation of the profile. -/
structure Path (D : Modular H) (M A : VonNeumannAlgebra H) (U : Flow (Motion H)) : Prop where
  fix : ∀ t, U t D.vacuum = D.vacuum
  move : conjugate (U 1) M = A
  scale : ∀ r, 0 < r → ∀ t, D.boost M r * U t = U (r*t) * D.boost M r

namespace Path

variable {D : Modular H} {M A B C : VonNeumannAlgebra H}
  {U V W : Flow (Motion H)}

theorem trivial (D : Modular H) (M : VonNeumannAlgebra H) :
    Path D M M (Flow.trivial (Motion H)) where
  fix _ := rfl
  move := conjugate_one _
  scale _ _ _ := (mul_one _).trans (one_mul _).symm

theorem ratio (hu : Path D M A U) {r : ℝ} (hr : 0 < r) :
    D.boost A r = U (1-r) * D.boost M r := by
  rw [← hu.move, D.covariant _ _ (hu.fix 1) _ hr, ← U.neg, mul_assoc, hu.scale _ hr,
    ← mul_assoc, ← U.add, mul_neg_one, sub_eq_add_neg]

private theorem relative (hu : Path D M A U) (hv : Path D M B V) (hw : Path D M C W)
    (hm : conjugate (U 1) B = C) (t : ℝ) (ht : t ≤ 0) :
    Flow.conj (U 1)⁻¹ W t = V t * U t := by
  let r := 1-t
  have hr : 0 < r := sub_pos.mpr (by linarith)
  have htr : 1-r = t := sub_sub_cancel _ _
  have hb := D.covariant B _ (hu.fix 1) r hr
  rw [hm, hv.ratio hr, hw.ratio hr, htr, ← U.neg, mul_assoc,
    mul_assoc, hu.scale _ hr, mul_neg_one, ← mul_assoc, ← mul_assoc] at hb
  have he : W t = U 1 * V t * U (-r) := mul_right_cancel hb
  change (U 1)⁻¹ * W t * ((U 1)⁻¹)⁻¹ = V t * U t
  rw [inv_inv, he, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul,
    mul_assoc, ← U.add, add_comm (-r), ← sub_eq_add_neg, htr]

theorem commute (hu : Path D M A U) (hv : Path D M B V) (hw : Path D M C W)
    (hm : conjugate (U 1) B = C) (s t : ℝ) : Commute (U s) (V t) :=
  (Flow.commute_of_nonpos (hu.relative hv hw hm) t s).symm

theorem compose (hu : Path D M A U) (hv : Path D M B V) (hw : Path D M C W)
    (hm : conjugate (U 1) B = C) (t : ℝ) : W t = U t * V t := by
  have he := Flow.product_of_nonpos (hu.relative hv hw hm) t
  change (U 1)⁻¹ * W t * ((U 1)⁻¹)⁻¹ = V t * U t at he
  have hc : Commute (U 1) (V t * U t) :=
    (hu.commute hv hw hm 1 t).mul_right (U.commute 1 t)
  rw [inv_inv] at he
  apply mul_right_cancel (b := U 1)
  calc
    W t * U 1 = U 1 * (V t * U t) := by rw [← he, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    _ = V t * U t * U 1 := hc.eq
    _ = U t * V t * U 1 := by rw [(hu.commute hv hw hm t t).eq]

theorem unique (hu : Path D M A U) (hv : Path D M A V) : U = V := by
  apply Flow.ext
  intro t
  have he := hu.compose (trivial D M) hv hu.move t
  simpa only [show Flow.trivial (Motion H) t = 1 from rfl, mul_one] using he.symm

end Path
end UniqueCFT.Geometry.Wedge
end
