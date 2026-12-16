module

public import UniqueCFT.Analysis.Odds
import Mathlib.Tactic.Linarith

/-!
# Extreme cross-ratios

For a positive table with nonnegative ordered minors the largest cross-ratio
is attained at the bottom and top of each order. The rows and columns of an
arbitrary minor may be incomparable. We bound its logarithm along two paths,
through the bottom row and through the top row, and average the bounds.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

variable {A B : Type*} {P : A → B → ℝ} {C : ℝ}

private lemma log_cross_iff (hP : ∀ a b, 0 < P a b) (hC : 0 < C)
    (a a' : A) (b b' : B) :
    Real.log (P a b) + Real.log (P a' b') - Real.log (P a b') - Real.log (P a' b)
      ≤ Real.log C ↔ P a b * P a' b' ≤ C * (P a b' * P a' b) := by
  rw [← Real.log_le_log_iff (mul_pos (hP a b) (hP a' b'))
    (mul_pos hC (mul_pos (hP a b') (hP a' b))),
    Real.log_mul (hP a b).ne' (hP a' b').ne',
    Real.log_mul hC.ne' (mul_pos (hP a b') (hP a' b)).ne',
    Real.log_mul (hP a b').ne' (hP a' b).ne']
  constructor <;> intro h <;> linarith only [h]

lemma CrossRatioBound.log (h : CrossRatioBound P C)
    (hP : ∀ a b, 0 < P a b) (hC : 0 < C) (a a' : A) (b b' : B) :
    Real.log (P a b) + Real.log (P a' b') - Real.log (P a b') - Real.log (P a' b)
      ≤ Real.log C :=
  (log_cross_iff hP hC a a' b b').mpr (h a a' b b')

lemma CrossRatioBound.abs_log (h : CrossRatioBound P C)
    (hP : ∀ a b, 0 < P a b) (hC : 0 < C) (a a' : A) (b b' : B) :
    |Real.log (P a b) + Real.log (P a' b') - Real.log (P a b') - Real.log (P a' b)|
      ≤ Real.log C := by
  rw [abs_le]
  exact ⟨by linarith only [h.log hP hC a a' b' b], h.log hP hC a a' b b'⟩

variable [Preorder A] [BoundedOrder A] [Preorder B] [BoundedOrder B]

private lemma log_minor_extreme (F : A → B → ℝ)
    (h : ∀ ⦃a a' b b'⦄, a ≤ a' → b ≤ b' → F a b' + F a' b ≤ F a b + F a' b')
    (a a' : A) (b b' : B) :
    F a b + F a' b' - F a b' - F a' b ≤ F ⊥ ⊥ + F ⊤ ⊤ - F ⊥ ⊤ - F ⊤ ⊥ := by
  have along {i j : A} (hij : i ≤ j) (u v : B) :
      F i u + F j v - F i v - F j u ≤ F i ⊥ + F j ⊤ - F i ⊤ - F j ⊥ := by
    linarith only [h hij (bot_le : ⊥ ≤ u), h hij (le_top : v ≤ ⊤)]
  linarith only [along (bot_le : ⊥ ≤ a) b' b, along (bot_le : ⊥ ≤ a') b b',
    along (le_top : a ≤ ⊤) b b', along (le_top : a' ≤ ⊤) b' b]

/-- One extreme minor controls the full table without any loss in the constant. -/
lemma OrderedMinor.crossRatioBound (h : OrderedMinor P) (hP : ∀ a b, 0 < P a b)
    (he : P ⊥ ⊥ * P ⊤ ⊤ / (P ⊥ ⊤ * P ⊤ ⊥) ≤ C) :
    CrossRatioBound P C := by
  have hC : 0 < C := (div_pos (mul_pos (hP _ _) (hP _ _))
    (mul_pos (hP _ _) (hP _ _))).trans_le he
  have hlog : ∀ ⦃a a' b b'⦄, a ≤ a' → b ≤ b' →
      Real.log (P a b') + Real.log (P a' b) ≤ Real.log (P a b) + Real.log (P a' b') := by
    intro a a' b b' ha hb
    rw [← Real.log_mul (hP a b').ne' (hP a' b).ne',
      ← Real.log_mul (hP a b).ne' (hP a' b').ne']
    exact Real.log_le_log (mul_pos (hP a b') (hP a' b)) (h ha hb)
  intro a a' b b'
  apply (log_cross_iff hP hC a a' b b').mp
  exact (log_minor_extreme (fun i j => Real.log (P i j)) hlog a a' b b').trans
    ((log_cross_iff hP hC ⊥ ⊤ ⊥ ⊤).mpr ((div_le_iff₀ (mul_pos (hP _ _) (hP _ _))).mp he))

end UniqueCFT.Mixing

end
