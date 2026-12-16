module

public import UniqueCFT.Entropy.Transfer.Table
public import UniqueCFT.Entropy.StatePattern

/-! Exact finite tables under an arbitrary binary field. -/

@[expose] public section
noncomputable section

namespace UniqueCFT.Entropy.Transfer

open MeasureTheory

variable {ι : Type*}
    (ν : ProbabilityMeasure (ι → Bool)) {A B H : Finset ι}

/-- The two-block law retains every atom of the original distribution. -/
def pair (A B : Finset ι) (a : Pattern A) (b : Pattern B) : ℝ :=
  ν.toMeasure.real (cylinder a ∩ cylinder b)

def triple (a : Pattern A) (h : Pattern H) (b : Pattern B) : ℝ :=
  ν.toMeasure.real ((cylinder a ∩ cylinder b) ∩ cylinder h)

lemma pair_nonneg (a : Pattern A) (b : Pattern B) : 0 ≤ pair ν A B a b :=
  measureReal_nonneg

lemma pair_comm (a : Pattern A) (b : Pattern B) :
    pair ν A B a b = pair ν B A b a := by rw [pair, pair, Set.inter_comm]

variable [DecidableEq ι]

lemma row_pair (B : Finset ι) (a : Pattern A) :
    row (pair ν A B) a = ν.toMeasure.real (cylinder a) :=
  sum_inter_cylinder ν B (measurableSet_cylinder a)

lemma col_pair (A : Finset ι) (b : Pattern B) :
    col (pair ν A B) b = ν.toMeasure.real (cylinder b) := by
  unfold col
  simp_rw [pair_comm ν _ b]
  exact row_pair ν A b

lemma sum_pattern (A : Finset ι) :
    ∑ a : Pattern A, ν.toMeasure.real (cylinder a) = 1 := by
  simpa using sum_inter_cylinder ν A MeasurableSet.univ

lemma sum_pair (A B : Finset ι) : ∑ a, ∑ b, pair ν A B a b = 1 := by
  change ∑ a, row (pair ν A B) a = 1
  simp_rw [row_pair]
  exact sum_pattern ν A

/-- Conditional independence stated without division, even on null cells. -/
def Separates (A H B : Finset ι) : Prop :=
  ∀ (a : Pattern A) (h : Pattern H) (b : Pattern B),
    triple ν a h b * ν.toMeasure.real (cylinder h) =
      pair ν A H a h * pair ν H B h b

variable {ν}

/-- A zero-probability pattern at the separator contributes zero to both
sides of the conditional factorization. -/
theorem Separates.markov (hs : Separates ν A H B) :
    Markov (pair ν A B) (pair ν A H) (pair ν H B) := by
  intro a b
  have he : pair ν A B a b = ∑ h : Pattern H, triple ν a h b :=
    (sum_inter_cylinder ν H
      ((measurableSet_cylinder a).inter (measurableSet_cylinder b))).symm
  rw [he]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [row_pair, ← hs a h b]
  by_cases hp : ν.toMeasure.real (cylinder h) = 0
  · rw [hp, mul_zero, zero_div]
    exact le_antisymm ((measureReal_mono Set.inter_subset_right).trans hp.le)
      measureReal_nonneg
  exact (mul_div_cancel_right₀ _ hp).symm

theorem Separates.column_error_le (hs : Separates ν A H B)
    {P : Type*} [Fintype P] {π : Pattern A → P} {C ε : ℝ}
    (hC : 0 < C) (ht : Mixing.CrossRatioBound (pair ν H B) C)
    (hb : TestBound (row (pair ν A B)) (pair ν A H) π ε) (b : Pattern B) :
    columnError (row (pair ν A B)) π (fun a => density (pair ν A B) a b) ≤ 2 * C ^ 2 * ε :=
  hs.markov.column_error_le (pair_nonneg ν) (pair_nonneg ν) (pair_nonneg ν)
    (sum_pair ν A B) (sum_pair ν H B)
    (fun y => by rw [col_pair, col_pair]) hC ht hb b

end UniqueCFT.Entropy.Transfer
end
