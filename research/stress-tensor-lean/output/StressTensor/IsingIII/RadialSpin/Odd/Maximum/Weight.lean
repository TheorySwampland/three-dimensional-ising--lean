module

public import StressTensor.IsingIII.RadialSpin.Odd.Speed
import Mathlib.Tactic.Linarith

/-! A positive scalar Casimir forces the maximal speed of any of the
three coordinate generators. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd

open StressTensor.Unitarity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A nonzero finite-dimensional representation at spin s contains
a unit vector in the frequency s plane of the first generator. -/
theorem exists_casimir_weight [FiniteDimensional ℝ E] [Nontrivial E]
    (A : Angular E) {s : ℝ} (hs : 0 < s)
    (hc : ∀ v : E, A.C v = (s * (s + 1)) • v) :
    ∃ u : E, ‖u‖ = 1 ∧ A.X (A.X u) = -(s^2) • u := by
  obtain ⟨u, hu, hmax, hxx⟩ := exists_skew_max A.X A.skewX
  have hu' : u ≠ 0 := norm_pos_iff.mp (hu.symm ▸ one_pos)
  have hp : 0 < ‖A.X u‖ := by
    by_contra! hz
    have hX (w : E) : A.X w = 0 := norm_le_zero_iff.mp
      ((hmax w).trans (mul_nonpos_of_nonpos_of_nonneg hz (norm_nonneg w)))
    have hY (w : E) : A.Y w = 0 := by rw [← A.ZX w, hX, hX, map_zero, sub_zero]
    have hZ (w : E) : A.Z w = 0 := by rw [← A.XY w, hX, hX, map_zero, sub_zero]
    apply smul_ne_zero (mul_pos hs (add_pos hs one_pos)).ne' hu'
    rw [← hc, Angular.C, hX, hY, hZ, neg_zero, sub_zero, sub_zero]
  have h := smul_left_injective ℝ (m := u) hu'
    ((casimir_at_max A hp u hmax hxx).symm.trans (hc u))
  have he : ‖A.X u‖ = s := by
    apply mul_right_cancel₀ (add_pos (add_pos hp hs) one_pos).ne'
    linarith only [h]
  exact ⟨u, hu, he ▸ hxx⟩

end StressTensor.IsingIII.RadialSpin.Odd
