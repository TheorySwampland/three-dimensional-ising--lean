module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A quadratic Hellinger cost for one refinement

Refine an atom of mass p under one law and q under the other. If the
conditional likelihood ratio is within ε of one, the squared Hellinger
cost increases by at most ε² times the arithmetic mean of the two masses.
All inequalities are written without dividing by a possibly zero mass.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing.Hellinger

open Real

/-- Contribution of a single atom to the squared Hellinger distance,
in the convention without the factor one half. -/
def gap (p q : ℝ) : ℝ := (√p - √q) ^ 2

lemma gap_eq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    gap p q = p + q - 2 * (√p * √q) := by
  unfold gap
  rw [sub_sq, sq_sqrt hp, sq_sqrt hq]
  ring

lemma sqrt_product_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    √p * √q ≤ (p + q) / 2 := by
  have h : 0 ≤ gap p q := sq_nonneg _
  rw [gap_eq hp hq] at h
  linarith only [h]

lemma abs_root_factor {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    |p - q| = |√p - √q| * (√p + √q) := by
  have h : p - q = (√p + √q) * (√p - √q) := by
    rw [← sq_sub_sq, sq_sqrt hp, sq_sqrt hq]
  rw [h, abs_mul, abs_of_nonneg (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)), mul_comm]

lemma gap_le_of_relative {p q ε : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : |p - q| ≤ ε * q) :
    gap p q ≤ ε ^ 2 * q := by
  rcases hq.eq_or_lt with hq | hq
  · subst q
    have hz : p = 0 := abs_nonpos_iff.mp (by simpa using h)
    simp [hz, gap]
  have h₁ : |√p - √q| * √q ≤ ε * q := by
    rw [abs_root_factor hp hq.le] at h
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sqrt_nonneg _))
      (abs_nonneg _)).trans h
  have h₂ : |√p - √q| ≤ ε * √q := by
    apply le_of_mul_le_mul_right _ (sqrt_pos.mpr hq)
    rw [mul_assoc, mul_self_sqrt hq.le]
    exact h₁
  have hs := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rwa [sq_abs, mul_pow, sq_sqrt hq.le] at hs

variable {ι : Type*} [Fintype ι] (p q : ι → ℝ) {P Q ε : ℝ}

private lemma sum_gap (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    (∑ i, gap (p i) (q i)) =
      (∑ i, p i) + (∑ i, q i) - 2 * (∑ i, √(p i) * √(q i)) := by
  simp only [gap_eq (hp _) (hq _), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]

/-- The squared distance contributed by the children of one atom. -/
theorem refinement (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hP : ∑ i, p i = P) (hQ : ∑ i, q i = Q)
    (h : ∀ i, |p i * Q - q i * P| ≤ ε * (q i * P)) :
    (∑ i, gap (p i) (q i)) ≤ gap P Q + ε ^ 2 * ((P + Q) / 2) := by
  have hP₀ : 0 ≤ P := hP ▸ Finset.sum_nonneg fun i _ => hp i
  have hQ₀ : 0 ≤ Q := hQ ▸ Finset.sum_nonneg fun i _ => hq i
  let A := ∑ i, √(p i) * √(q i)
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
  have hsum : (∑ i, gap (p i * Q) (q i * P)) ≤ ε ^ 2 * (Q * P) := by
    rw [← hQ, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => gap_le_of_relative
      (mul_nonneg (hp i) (by rw [hQ]; exact hQ₀)) (mul_nonneg (hq i) hP₀) (by rw [hQ]; exact h i)
  have hprod : (∑ i, √(p i * Q) * √(q i * P)) = A * (√P * √Q) := by
    unfold A
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sqrt_mul (hp i), sqrt_mul (hq i)]
    ring
  rw [sum_gap _ _ (fun i => mul_nonneg (hp i) hQ₀) (fun i => mul_nonneg (hq i) hP₀),
    ← Finset.sum_mul, ← Finset.sum_mul, hP, hQ, hprod] at hsum
  have hinc : 2 * (√P * √Q) - 2 * A ≤ ε ^ 2 * (√P * √Q) := by
    rcases (mul_nonneg (sqrt_nonneg P) (sqrt_nonneg Q)).eq_or_lt with hz | hz
    · rw [← hz]
      linarith only [hA]
    apply le_of_mul_le_mul_right _ hz
    have hs : (√P * √Q) ^ 2 = P * Q := by rw [mul_pow, sq_sqrt hP₀, sq_sqrt hQ₀]
    rw [sub_mul, mul_assoc 2 (√P * √Q), mul_assoc (ε ^ 2), ← sq, hs]
    linarith only [hsum]
  have hfinal := hinc.trans (mul_le_mul_of_nonneg_left (sqrt_product_le hP₀ hQ₀) (sq_nonneg _))
  rw [sum_gap p q hp hq, hP, hQ, gap_eq hP₀ hQ₀]
  unfold A at hfinal
  linarith only [hfinal]

/-- The total variation norm is at most twice the Hellinger distance. -/
theorem l1_of_gap (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hP : ∑ i, p i = 1) (hQ : ∑ i, q i = 1)
    (m : ℕ) (he : 0 ≤ ε) (h : (∑ i, gap (p i) (q i)) ≤ m * ε ^ 2) :
    (∑ i, |p i - q i|) ≤ 2 * √(m : ℝ) * ε := by
  have hplus : (∑ i, (√(p i) + √(q i)) ^ 2) ≤ 4 := by
    calc
      _ ≤ ∑ i, 2 * (p i + q i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [add_sq, sq_sqrt (hp i), sq_sqrt (hq i)]
        linarith only [sqrt_product_le (hp i) (hq i)]
      _ = 4 := by rw [← Finset.mul_sum, Finset.sum_add_distrib, hP, hQ]; norm_num
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => |√(p i) - √(q i)|) (fun i => √(p i) + √(q i))
  simp only [← abs_root_factor (hp _) (hq _), sq_abs] at hc
  apply le_of_sq_le_sq _ (by positivity)
  refine (hc.trans (mul_le_mul h hplus (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity))).trans_eq ?_
  rw [mul_pow, mul_pow, sq_sqrt (Nat.cast_nonneg m)]
  ring

end UniqueCFT.Mixing.Hellinger

end
