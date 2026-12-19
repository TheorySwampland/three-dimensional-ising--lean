module

public import StressTensor.IsingIII.RadialSpin.Odd.Automatic.Quadratic.Polar
import Mathlib.Tactic.Linarith

/-! Tracing the cubic identity in two ways first makes the contraction
symmetric and trace-free, then forces it to vanish. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Automatic.Quadratic

open UniqueCFT UniqueCFT.Radial

variable (B : Form)
    (hb : ∀ i j x y, B i j x y = B i j y x)
    (hs : ∀ i j x, B i j x x = B j i x x)
    (ht : ∀ x, (∑ i, B i i x x) = 0)
    (hd : ∀ x j, sqLength x * (∑ i, B i j (axis i) x) = 2 * ∑ i, x i * B i j x x)

private theorem sum_axis (k : Fin 3) (d : Fin 3 → ℝ) :
    (∑ i, axis k i * d i) = d k := by
  simp [axis, Pi.single_apply]

private theorem sum_axis' (k : Fin 3) (d : Fin 3 → ℝ) :
    (∑ i, axis i k * d i) = d k := by
  simp [axis, Pi.single_apply]

include hb hd in
theorem contraction_eq (j k : Fin 3) :
    contraction B j k = 2 * ∑ i, coeff B k j i i := by
  have h : (∑ i, (axis i i * contraction B j k + axis k i * contraction B j i +
      axis i k * contraction B j i)) =
      2 * ∑ i, (coeff B i j i k + coeff B i j k i + coeff B k j i i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => polarized B hb hd j i i k
  have he (i) : coeff B i j k i = coeff B i j i k := hb i j _ _
  simp only [axis_self, one_mul, Finset.sum_add_distrib, sum_axis, sum_axis', he,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  unfold contraction at h ⊢
  push_cast at h
  linarith only [h]

include hb hs ht hd in
theorem contraction_zero (j k : Fin 3) : contraction B j k = 0 := by
  have hsym : contraction B j k = contraction B k j := by
    rw [contraction_eq B hb hd, contraction_eq B hb hd]
    exact congrArg (2 * ·) (Finset.sum_congr rfl fun i _ => coeff_symm B hb hs k j i i)
  have htr : (∑ i, contraction B i i) = 0 := by
    simp_rw [contraction_eq B hb hd]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [coeff_trace B hb ht, Finset.sum_const_zero, mul_zero]
  have h : (∑ i, (axis i j * contraction B i k + axis k i * contraction B i j +
      axis j k * contraction B i i)) =
      2 * ∑ i, (coeff B j i i k + coeff B i i k j + coeff B k i j i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => polarized B hb hd i j i k
  have he (i) : coeff B j i i k = coeff B i j i k := coeff_symm B hb hs j i i k
  have hf (i) : coeff B k i j i = coeff B i k i j :=
    (coeff_symm B hb hs k i j i).trans (hb i k _ _)
  simp only [Finset.sum_add_distrib, he, hf, coeff_trace B hb ht] at h
  rw [sum_axis' j (fun i => contraction B i k), sum_axis k (fun i => contraction B i j),
    ← Finset.mul_sum, htr] at h
  unfold contraction at hsym ⊢
  simp only [contraction] at h
  linarith only [h, hsym]

include hb hs ht hd in
theorem trace_right (i j : Fin 3) : (∑ k, coeff B i j k k) = 0 := by
  linarith only [contraction_eq B hb hd j i, contraction_zero B hb hs ht hd j i]

include hb hs ht hd in
theorem repeated (i j k : Fin 3) :
    coeff B i j k k + 2 * coeff B k j i k = 0 := by
  have h := polarized B hb hd j i k k
  have he : coeff B k j k i = coeff B k j i k := hb k j _ _
  simp only [contraction_zero B hb hs ht hd, mul_zero, he] at h
  linarith only [h]

end StressTensor.IsingIII.RadialSpin.Odd.Automatic.Quadratic
end
