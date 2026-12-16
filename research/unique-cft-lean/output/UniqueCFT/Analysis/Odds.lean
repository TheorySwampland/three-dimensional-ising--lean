module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cross-ratio bounds for finite tables

All entries may be unnormalized. The inequalities use products so that
zero rows and columns caused by nonnegative reweighting are harmless.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

variable {A B I : Type*}

/-- Every two-by-two cross-ratio of the table is at most `C`. -/
def CrossRatioBound (P : A → B → ℝ) (C : ℝ) : Prop :=
  ∀ a a' b b', P a b * P a' b' ≤ C * (P a b' * P a' b)

/-- Total positivity of order two with the orders specified by the two blocks. -/
def OrderedMinor [Preorder A] [Preorder B] (P : A → B → ℝ) : Prop :=
  ∀ ⦃a a' b b'⦄, a ≤ a' → b ≤ b' → P a b' * P a' b ≤ P a b * P a' b'

namespace CrossRatioBound

variable {P : A → B → ℝ} {C D : ℝ}

lemma mono (h : CrossRatioBound P C) (hp : ∀ a b, 0 ≤ P a b) (hcd : C ≤ D) :
    CrossRatioBound P D :=
  fun a a' b b' => (h a a' b b').trans
    (mul_le_mul_of_nonneg_right hcd (mul_nonneg (hp a b') (hp a' b)))

lemma transpose (h : CrossRatioBound P C) :
    CrossRatioBound (fun b a => P a b) C := by
  intro b b' a a'
  rw [mul_comm (P a' b)]
  exact h a a' b b'

/-- The factors can include indicators, likelihoods and arbitrary finite tilts. -/
lemma reweight (h : CrossRatioBound P C) (u : A → ℝ) (v : B → ℝ)
    (hu : ∀ a, 0 ≤ u a) (hv : ∀ b, 0 ≤ v b) :
    CrossRatioBound (fun a b => u a * P a b * v b) C := by
  intro a a' b b'
  have h' := mul_le_mul_of_nonneg_left (h a a' b b')
    (mul_nonneg (mul_nonneg (hu a) (hu a')) (mul_nonneg (hv b) (hv b')))
  convert h' using 1 <;> ring

/-- Positive linear maps on one side preserve every cross-ratio bound. -/
lemma mapLeft [Fintype A] (h : CrossRatioBound P C) (K : I → A → ℝ)
    (hK : ∀ i a, 0 ≤ K i a) :
    CrossRatioBound (fun i b => ∑ a, K i a * P a b) C := by
  intro i i' b b'
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun a' _ => ?_
  have h' := mul_le_mul_of_nonneg_left (h a a' b b') (mul_nonneg (hK i a) (hK i' a'))
  convert h' using 1 <;> ring

lemma mapRight [Fintype B] (h : CrossRatioBound P C) (K : I → B → ℝ)
    (hK : ∀ i b, 0 ≤ K i b) :
    CrossRatioBound (fun a i => ∑ b, K i b * P a b) C :=
  (h.transpose.mapLeft K hK).transpose

end CrossRatioBound

end UniqueCFT.Mixing

end
