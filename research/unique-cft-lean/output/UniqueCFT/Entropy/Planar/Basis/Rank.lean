module

public import UniqueCFT.Entropy.Planar.Basis.Columns
import Mathlib.Tactic.Linarith

/-! The finite rank obstruction in an abelian corner. On any nonzero
part of the initial projection, a collection of columns cannot fit
inside a strictly shorter collection. The proof uses only Bessel's
inequality and commutation of the scalar coefficients. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Basis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : Op H} {S : VonNeumannAlgebra H}

theorem corner_commute (hc : AbelianCorner Q S) {x y : Op H}
    (hx : x ∈ S) (hy : y ∈ S) (hx₁ : Q * x = x) (hx₂ : x * Q = x)
    (hy₁ : Q * y = y) (hy₂ : y * Q = y) : Commute x y := by
  simpa only [hx₁, hx₂, hy₁, hy₂] using hc x hx y hy

theorem coefficient_energy (hq : IsStarProjection Q) (hc : AbelianCorner Q S)
    {v w : Op H} (hv : v ∈ S) (hw : w ∈ S) (hvq : v * Q = v) (hwq : w * Q = w)
    (x : H) : ‖star v (w x)‖ ^ 2 = ‖star w (v x)‖ ^ 2 := by
  have he := corner_commute hc (mul_mem (star_mem hv) hw) (mul_mem (star_mem hw) hv)
    (by rw [← mul_assoc, supported_star hq hvq]) (by rw [mul_assoc, hwq])
    (by rw [← mul_assoc, supported_star hq hwq]) (by rw [mul_assoc, hvq])
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp (star w), norm_sq_star, norm_sq_star (star w * v),
    star_mul, star_star, star_mul, star_star, he.eq]

namespace Columns

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {s : Finset ι} {v : ι → Op H} {t : Finset κ} {w : κ → Op H}
    (h : Columns Q S s v) (k : Columns Q S t w)
include h k

theorem rank (hq : IsStarProjection Q) (hc : AbelianCorner Q S)
    (hlt : s.card < t.card) {x : H} (hx : Q x = x)
    (hfit : ∀ i ∈ t, block s v (w i x) = w i x) : x = 0 := by
  have hle : (t.card : ℝ) * ‖x‖ ^ 2 ≤ (s.card : ℝ) * ‖x‖ ^ 2 := by
    calc
      _ = ∑ _i ∈ t, ‖x‖ ^ 2 := by simp
      _ = ∑ i ∈ t, ∑ j ∈ s, ‖star (v j) (w i x)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [h.block_energy, hfit i hi, k.norm_sq x hx i hi]
      _ = ∑ j ∈ s, ∑ i ∈ t, ‖star (w i) (v j x)‖ ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi =>
          coefficient_energy hq hc (h.mem j hj) (k.mem i hi) (h.support j hj) (k.support i hi) x
      _ ≤ ∑ j ∈ s, ‖v j x‖ ^ 2 := Finset.sum_le_sum fun j _ => k.bessel (v j x)
      _ = ∑ _j ∈ s, ‖x‖ ^ 2 := Finset.sum_congr rfl fun j hj => h.norm_sq x hx j hj
      _ = _ := by simp
  by_contra hn
  exact (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt : (s.card : ℝ) < t.card)
    (sq_pos_of_pos (norm_pos_iff.mpr hn))).not_ge hle

theorem defect_zero (hq : IsStarProjection Q) (hc : AbelianCorner Q S)
    (hlt : s.card < t.card) {d : Op H} (hd : Q * d = d)
    (hfit : ∀ i ∈ t, (1 - block s v) * w i * d = 0) : d = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  apply h.rank k hq hc hlt (show Q (d x) = d x from DFunLike.congr_fun hd x)
  intro i hi
  have he := hfit i hi
  rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at he
  exact DFunLike.congr_fun he.symm x

end Columns
end UniqueCFT.Entropy.Planar.Basis
end
