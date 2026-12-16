module

public import UniqueCFT.Analysis.Odds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cross ratios of products of finite tables

Pair the summands with their transposes in the intermediate indices.
The difference of the two products is the product of the two minors.
This gives a multiplicative bound on the excess over one, without
row normalization, invertibility or strict positivity.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

private lemma abs_diff_le {a b p : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a)
    (h : a ≤ (1 + p) * b) (h' : b ≤ (1 + p) * a) : |a - b| ≤ p * a := by
  rw [abs_le]
  constructor
  · linarith only [h']
  · rcases le_total a b with hle | hle
    · exact (sub_nonpos.mpr hle).trans (mul_nonneg hp ha)
    · linarith only [h, mul_le_mul_of_nonneg_left hle hp]

private lemma paired_minor {a b c d p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hab : a ≤ (1 + p) * b) (hba : b ≤ (1 + p) * a)
    (hcd : c ≤ (1 + q) * d) (hdc : d ≤ (1 + q) * c) :
    a * c + b * d ≤ (1 + p * q / 2) * (a * d + b * c) := by
  have h₁ := mul_le_mul (abs_diff_le hp ha hab hba) (abs_diff_le hq hd hdc hcd)
    (abs_nonneg _) (mul_nonneg hp ha)
  have h₂ := mul_le_mul (abs_diff_le hp hb hba hab) (abs_diff_le hq hc hcd hdc)
    (abs_nonneg _) (mul_nonneg hp hb)
  rw [abs_sub_comm d c, ← abs_mul] at h₁
  rw [abs_sub_comm b a, ← abs_mul] at h₂
  linarith only [(le_abs_self _).trans h₁, (le_abs_self _).trans h₂]

private lemma sum_le_of_pairs {B : Type*} [Fintype B] {f g : B → B → ℝ}
    (h : ∀ i j, f i j + f j i ≤ g i j + g j i) :
    (∑ i, ∑ j, f i j) ≤ ∑ i, ∑ j, g i j := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => h i j
  simp only [Finset.sum_add_distrib] at hsum
  have hs (F : B → B → ℝ) : (∑ i, ∑ j, F j i) = ∑ i, ∑ j, F i j := Finset.sum_comm
  rw [hs f, hs g] at hsum
  linarith only [hsum]

namespace CrossRatioBound

variable {A B E : Type*} [Fintype B] {P : A → B → ℝ} {Q : B → E → ℝ} {p q : ℝ}

/-- The excess over one contracts multiplicatively under matrix multiplication.
The factor one half comes from pairing the two orders of the middle states. -/
theorem comp_half (hP : CrossRatioBound P (1 + p)) (hQ : CrossRatioBound Q (1 + q))
    (hP₀ : ∀ a b, 0 ≤ P a b) (hQ₀ : ∀ b e, 0 ≤ Q b e)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    CrossRatioBound (fun a e => ∑ b, P a b * Q b e) (1 + p * q / 2) := by
  intro a a' e e'
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  apply sum_le_of_pairs
  intro i j
  have h := paired_minor hp hq
    (mul_nonneg (hP₀ a i) (hP₀ a' j)) (mul_nonneg (hP₀ a j) (hP₀ a' i))
    (mul_nonneg (hQ₀ i e) (hQ₀ j e')) (mul_nonneg (hQ₀ i e') (hQ₀ j e))
    (hP a a' i j) (hP a a' j i) (hQ i j e e') (hQ i j e' e)
  convert h using 1 <;> ring

/-- A weaker form with an associative bound on the excess. -/
theorem comp (hP : CrossRatioBound P (1 + p)) (hQ : CrossRatioBound Q (1 + q))
    (hP₀ : ∀ a b, 0 ≤ P a b) (hQ₀ : ∀ b e, 0 ≤ Q b e)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    CrossRatioBound (fun a e => ∑ b, P a b * Q b e) (1 + p * q) :=
  (hP.comp_half hQ hP₀ hQ₀ hp hq).mono
    (fun a e => Finset.sum_nonneg fun b _ => mul_nonneg (hP₀ a b) (hQ₀ b e))
    (by linarith only [mul_nonneg hp hq])

/-- Arbitrary nonnegative single-site weights can be inserted at the
intermediate state without changing the estimate. -/
theorem comp_weighted (hP : CrossRatioBound P (1 + p)) (hQ : CrossRatioBound Q (1 + q))
    (hP₀ : ∀ a b, 0 ≤ P a b) (hQ₀ : ∀ b e, 0 ≤ Q b e)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (w : B → ℝ) (hw : ∀ b, 0 ≤ w b) :
    CrossRatioBound (fun a e => ∑ b, P a b * w b * Q b e) (1 + p * q) := by
  have h : CrossRatioBound (fun a b => P a b * w b) (1 + p) := by
    simpa only [one_mul] using hP.reweight (fun _ => 1) w (fun _ => zero_le_one) hw
  exact h.comp hQ (fun a b => mul_nonneg (hP₀ a b) (hw b)) hQ₀ hp hq

end CrossRatioBound
end UniqueCFT.Mixing
end
