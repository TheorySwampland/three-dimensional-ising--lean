module

public import UniqueCFT.Entropy.WordEntropy
public import UniqueCFT.Entropy.WordAdjoin
import Mathlib.Tactic.Ring

/-!
# Finite mutual information on a complex Hilbert space

The variational integral on two commuting matrix factors is the sum of
their entropies minus the entropy of the join. Three matrix factors give
the chain rule. With the first two factors fixed the third partner may
then be any algebra with internal matrix approximation.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B P : VonNeumannAlgebra H} {Ω : H}

namespace Spectrum

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    (R : Spectrum A ι) (S : Spectrum B κ) (ha : Factor A) (hab : Apart A B)

theorem product_row (Ω : H) (i : ι) :
    ∑ j, (R.product S ha hab).weights Ω (i,j) = R.weights Ω i := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, weights, ← Ray.expect_eq]
  change ∑ j, expect Ω ((R.ray i).p * (S.ray j).p) = _
  rw [← map_sum, ← Finset.mul_sum, S.total, mul_one]

theorem product_column (Ω : H) (j : κ) :
    ∑ i, (R.product S ha hab).weights Ω (i,j) = S.weights Ω j := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, weights, ← Ray.expect_eq]
  change ∑ i, expect Ω ((R.ray i).p * (S.ray j).p) = _
  rw [← map_sum, ← Finset.sum_mul, R.total, one_mul]

theorem product_cross (Ω : H) :
    ∑ z, (R.product S ha hab).weights Ω z * Real.log (R.independent S Ω z) =
      -R.entropy Ω - S.entropy Ω := by
  let W := R.product S ha hab
  have he (i : ι) (j : κ) : W.weights Ω (i,j) * Real.log (R.independent S Ω (i,j)) =
      W.weights Ω (i,j) * Real.log (R.weights Ω i) +
      W.weights Ω (i,j) * Real.log (S.weights Ω j) := by
    by_cases hz : W.weights Ω (i,j) = 0
    · simp [hz]
    have hp := R.product_positive S ha hab (i,j)
      (lt_of_le_of_ne ((W.ray (i,j)).weight_nonneg Ω) (Ne.symm hz))
    have hn : R.weights Ω i * S.weights Ω j ≠ 0 := hp.ne'
    rw [independent, Real.log_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn), mul_add]
  rw [Fintype.sum_prod_type]
  simp only [← show W = R.product S ha hab from rfl, he, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => W.weights Ω (i,j) * Real.log (S.weights Ω j))]
  simp only [W, ← Finset.sum_mul, product_row, product_column, entropy, neg_neg, sub_neg_eq_add]

include ha hab in
theorem mutual_eq {T : Spectrum (join A B) τ} (hΩ : ‖Ω‖ = 1)
    (hr : R.Diagonal Ω) (hs : S.Diagonal Ω) (ht : T.Diagonal Ω) :
    mutualInfo Ω A B = R.entropy Ω + S.entropy Ω - T.entropy Ω := by
  have he := Diagonal.integral (R.product S ha hab) ht hΩ
    (R.product_positive S ha hab) (fun _ hu => resolvent_sum ha hab hΩ hr hs ht hu)
  rw [mutualInfo, he, R.product_cross S ha hab]
  ring

end Spectrum

/-- Entropy in the finite factor itself. All uses of this real quantity
are restricted to matrix factors. -/
def factorEntropy (Ω : H) (A : VonNeumannAlgebra H) : ℝ :=
  sSup {r | ∃ n, ∃ R : Spectrum A (Fin n), R.Diagonal Ω ∧ r = R.entropy Ω}

theorem Spectrum.Diagonal.factor_eq {n : ℕ} {R : Spectrum A (Fin n)} (hr : R.Diagonal Ω) :
    factorEntropy Ω A = R.entropy Ω := by
  have hs : {r | ∃ m, ∃ S : Spectrum A (Fin m), S.Diagonal Ω ∧ r = S.entropy Ω} =
      {R.entropy Ω} := by
    ext x
    constructor
    · rintro ⟨m, S, hs, rfl⟩
      exact hs.entropy_eq hr
    · rintro rfl
      exact ⟨n, R, hr, rfl⟩
  rw [factorEntropy, hs, csSup_singleton]

theorem mutual_eq_entropy (hΩ : ‖Ω‖ = 1) (ha : Factor A) (hb : Factor B) (hab : Apart A B) :
    mutualInfo Ω A B = factorEntropy Ω A + factorEntropy Ω B - factorEntropy Ω (join A B) := by
  have : Nontrivial H := ⟨Ω, 0, by intro h; simp [h] at hΩ⟩
  obtain ⟨m, R, hr⟩ := ha.exists_diagonal Ω
  obtain ⟨n, S, hs⟩ := hb.exists_diagonal Ω
  obtain ⟨k, T, ht⟩ := (ha.join_factor hb hab).exists_diagonal Ω
  rw [hr.factor_eq, hs.factor_eq, ht.factor_eq]
  exact R.mutual_eq S ha hab hΩ hr hs ht

/-- The finite-side chain identity when the partner is a matrix factor. -/
theorem chain_factor (hΩ : ‖Ω‖ = 1) (ha : Factor A) (hb : Factor B)
    (hp : Factor P) (hab : Apart A B) (hpa : Apart P A) (hpb : Apart P B) :
    mutualInfo Ω (join A B) P =
      mutualInfo Ω A P + mutualInfo Ω B (join P A) - mutualInfo Ω B A := by
  have : Nontrivial H := ⟨Ω, 0, by intro h; simp [h] at hΩ⟩
  rw [mutual_eq_entropy hΩ (ha.join_factor hb hab) hp (hpa.join_right hpb).symm,
    mutual_eq_entropy hΩ ha hp hpa.symm,
    mutual_eq_entropy hΩ hb (hp.join_factor ha hpa) (hpb.join_left hab).symm,
    mutual_eq_entropy hΩ hb ha hab.symm,
    join_comm B A, join_comm A P, join_comm B (join P A), join_assoc P A B,
    join_comm (join A B) P]
  ring

/-- No matrix approximation is needed on either of the first two fixed
factors beyond the factors themselves. -/
theorem chain_approximable (hΩ : ‖Ω‖ = 1) (ha : Factor A) (hb : Factor B)
    (hp : Approximable P) (hab : Apart A B) (hpa : Apart P A) (hpb : Apart P B) :
    mutualInfo Ω (join A B) P =
      mutualInfo Ω A P + mutualInfo Ω B (join P A) - mutualInfo Ω B A := by
  have : Nontrivial H := ⟨Ω, 0, by intro h; simp [h] at hΩ⟩
  obtain ⟨S, hs⟩ := hp
  have h₁ := (hs.inner Ω).mutual_tendsto hΩ (ha.join_factor hb hab) (hpa.join_right hpb).symm
  have h₂ := (hs.inner Ω).mutual_tendsto hΩ ha hpa.symm
  have h₃ := (hs.adjoin A Ω).mutual_tendsto hΩ hb (hab.join_left hpb).symm
  rw [join_comm P A]
  refine tendsto_nhds_unique_of_eventuallyEq h₁ ((h₂.add h₃).sub_const (mutualInfo Ω B A)) ?_
  apply Eventually.of_forall
  intro n
  simpa only [join_comm A (S n)] using chain_factor hΩ ha hb (hs.factor n) hab
    (hpa.mono (hs.subset n) le_rfl) (hpb.mono (hs.subset n) le_rfl)

end UniqueCFT.Entropy.PulseWord.Algebra
end
