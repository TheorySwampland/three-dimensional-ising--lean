module

public import UniqueCFT.Analysis.OddsExtreme

/-!
# The logarithmic cross ratio of the extreme entries

On a positive table satisfying the ordered minor inequality this single
number bounds all absolute log cross ratios. It is also the least such
bound, independently of row and column normalization.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

variable {A B : Type*} [Preorder A] [BoundedOrder A] [Preorder B] [BoundedOrder B]
    {P : A → B → ℝ} {C : ℝ}

/-- Logarithm of the odds ratio between the two extreme configurations. -/
def extremeLogOdds (P : A → B → ℝ) : ℝ :=
  Real.log (P ⊥ ⊥ * P ⊤ ⊤ / (P ⊥ ⊤ * P ⊤ ⊥))

theorem CrossRatioBound.extremeLogOdds_le (h : CrossRatioBound P C)
    (hP : ∀ a b, 0 < P a b) : extremeLogOdds P ≤ Real.log C :=
  Real.log_le_log (div_pos (mul_pos (hP _ _) (hP _ _)) (mul_pos (hP _ _) (hP _ _)))
    ((div_le_iff₀ (mul_pos (hP _ _) (hP _ _))).mpr (h ⊥ ⊤ ⊥ ⊤))

theorem CrossRatioBound.extremeLogOdds_le_excess {d : ℝ} (h : CrossRatioBound P (1 + d))
    (hP : ∀ a b, 0 < P a b) (hd : 0 ≤ d) : extremeLogOdds P ≤ d := by
  refine (h.extremeLogOdds_le hP).trans ?_
  exact (Real.log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg zero_lt_one hd)).trans_eq
    (add_sub_cancel_left _ _)

theorem OrderedMinor.extremeLogOdds_nonneg (h : OrderedMinor P)
    (hP : ∀ a b, 0 < P a b) : 0 ≤ extremeLogOdds P :=
  Real.log_nonneg ((one_le_div (mul_pos (hP _ _) (hP _ _))).mpr (h bot_le bot_le))

theorem OrderedMinor.crossRatioBound_exp (h : OrderedMinor P)
    (hP : ∀ a b, 0 < P a b) : CrossRatioBound P (Real.exp (extremeLogOdds P)) := by
  apply h.crossRatioBound hP
  rw [extremeLogOdds, Real.exp_log
    (div_pos (mul_pos (hP _ _) (hP _ _)) (mul_pos (hP _ _) (hP _ _)))]

theorem OrderedMinor.abs_log_le_extreme (h : OrderedMinor P)
    (hP : ∀ a b, 0 < P a b) (a a' : A) (b b' : B) :
    |Real.log (P a b) + Real.log (P a' b') - Real.log (P a b') - Real.log (P a' b)| ≤
      extremeLogOdds P := by
  simpa only [Real.log_exp] using (h.crossRatioBound_exp hP).abs_log hP
    (Real.exp_pos _) a a' b b'

end UniqueCFT.Mixing
end
