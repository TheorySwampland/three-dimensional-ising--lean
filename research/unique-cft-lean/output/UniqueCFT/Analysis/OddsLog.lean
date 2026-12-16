module

public import UniqueCFT.Analysis.OddsChain
public import UniqueCFT.Analysis.OddsExtreme
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logarithmic mixing along a finite chain

If each one-step log cross ratio is bounded by `d i ≤ D`, the endpoint
log cross ratio is bounded by the product of the `d i`, times a factor
depending only on `D` and the length. Internal one-site tilts are free.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

variable {A B : Type*} {P : A → B → ℝ} {d D : ℝ}

/-- Pass from an absolute logarithmic cross-ratio bound to a multiplicative
one without any normalization of the table. -/
theorem CrossRatioBound.of_abs_log (hP : ∀ a b, 0 < P a b)
    (h : ∀ a a' b b',
      |Real.log (P a b) + Real.log (P a' b') - Real.log (P a b') - Real.log (P a' b)| ≤ d) :
    CrossRatioBound P (Real.exp d) := by
  intro a a' b b'
  rw [← Real.log_le_log_iff (mul_pos (hP a b) (hP a' b'))
    (mul_pos (Real.exp_pos _) (mul_pos (hP a b') (hP a' b))),
    Real.log_mul (hP a b).ne' (hP a' b').ne',
    Real.log_mul (Real.exp_pos _).ne' (mul_pos (hP a b') (hP a' b)).ne',
    Real.log_mul (hP a b').ne' (hP a' b).ne', Real.log_exp]
  linarith only [(le_abs_self _).trans (h a a' b b')]

theorem CrossRatioBound.abs_log_le_excess (h : CrossRatioBound P (1 + d))
    (hP : ∀ a b, 0 < P a b) (hd : 0 ≤ d) (a a' : A) (b b' : B) :
    |Real.log (P a b) + Real.log (P a' b') - Real.log (P a b') - Real.log (P a' b)| ≤ d := by
  have hp : 0 < 1 + d := add_pos_of_pos_of_nonneg zero_lt_one hd
  exact (h.abs_log hP hp a a' b b').trans
    ((Real.log_le_sub_one_of_pos hp).trans_eq (by ring))

theorem CrossRatioBound.exp_to_linear (h : CrossRatioBound P (Real.exp d))
    (hP : ∀ a b, 0 ≤ P a b) (hd : 0 ≤ d) (hD : d ≤ D) :
    CrossRatioBound P (1 + Real.exp D * d) := by
  apply h.mono hP
  have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-d)) (Real.exp_pos d).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h₁
  linarith only [h₁, mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hD) hd]

universe u

variable (X : ℕ → Type u) [∀ i, Fintype (X i)]
  (K : ∀ i, X i → X (i + 1) → ℝ) (w : ∀ i, X i → ℝ)

/-- Intermediate weights may vanish for the multiplicative comparison.
There are `m + 1` transitions and `m` internal weights. -/
theorem kernelChain_crossRatioBound_exp (m : ℕ) (δ : ℕ → ℝ)
    (hK : ∀ i ≤ m, ∀ a b, 0 ≤ K i a b) (hw : ∀ i, 0 < i → i ≤ m → ∀ b, 0 ≤ w i b)
    (hδ : ∀ i ≤ m, 0 ≤ δ i) (hD : ∀ i ≤ m, δ i ≤ D)
    (h : ∀ i ≤ m, CrossRatioBound (K i) (Real.exp (δ i))) :
    CrossRatioBound (kernelChain X K w m)
      (1 + Real.exp D ^ (m + 1) * ∏ i ∈ Finset.range (m + 1), δ i) := by
  have hb := kernelChain_crossRatioBound X K w m (fun i => Real.exp D * δ i) hK hw
    (fun i hi => mul_nonneg (Real.exp_pos _).le (hδ i hi))
    (fun i hi => (h i hi).exp_to_linear (hK i hi) (hδ i hi) (hD i hi))
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] using hb

/-- Bounds for positive one-step tables give product decay of the absolute
log cross ratio between the endpoints of the chain. -/
theorem kernelChain_abs_log [∀ i, Nonempty (X i)] (m : ℕ) (δ : ℕ → ℝ)
    (hK : ∀ i ≤ m, ∀ a b, 0 < K i a b) (hw : ∀ i, 0 < i → i ≤ m → ∀ b, 0 < w i b)
    (hδ : ∀ i ≤ m, 0 ≤ δ i) (hD : ∀ i ≤ m, δ i ≤ D)
    (h : ∀ i ≤ m, ∀ a a' b b', |Real.log (K i a b) + Real.log (K i a' b') -
      Real.log (K i a b') - Real.log (K i a' b)| ≤ δ i)
    (a a' : X 0) (e e' : X (m + 1)) :
    |Real.log (kernelChain X K w m a e) + Real.log (kernelChain X K w m a' e') -
      Real.log (kernelChain X K w m a e') - Real.log (kernelChain X K w m a' e)| ≤
        Real.exp D ^ (m + 1) * ∏ i ∈ Finset.range (m + 1), δ i := by
  have hb := kernelChain_crossRatioBound_exp X K w m δ
    (fun i hi a b => (hK i hi a b).le) (fun i hi hi' b => (hw i hi hi' b).le)
    hδ hD (fun i hi => CrossRatioBound.of_abs_log (hK i hi) (h i hi))
  exact hb.abs_log_le_excess (kernelChain_pos X K w m hK hw)
    (mul_nonneg (pow_nonneg (Real.exp_pos _).le _)
      (Finset.prod_nonneg fun i hi => hδ i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))
    a a' e e'

end UniqueCFT.Mixing
end
