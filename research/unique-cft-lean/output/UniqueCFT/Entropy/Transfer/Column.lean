module

public import UniqueCFT.Entropy.Transfer.Average
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-!
# Recovering a full column by bounded separated tests

A density column at the distant endpoint factors through a second separating
surface. This converts the squared projection error of that column to a single
pairing. No inverse lower bound on the probability of the selected distant
pattern occurs in the error estimate.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Entropy.Transfer

variable {A H P : Type*} [Fintype A] [Fintype H] [Fintype P]

/-- An estimate for tests invisible to a finite first observation. -/
def TestBound (p : A → ℝ) (J : A → H → ℝ) (π : A → P) (ε : ℝ) : Prop :=
  ∀ f : A → ℝ, ∀ g : H → ℝ, (∀ a, |f a| ≤ 1) → (∀ h, |g h| ≤ 1) →
    Centered p π f → |∑ a, ∑ h, J a h * f a * g h| ≤ ε

/-- A single column used in the exact Markov factorization. -/
def Through (p : A → ℝ) (J : A → H → ℝ) (k : A → ℝ) (l : H → ℝ) : Prop :=
  ∀ a, p a * k a = ∑ h, J a h * l h

/-- The squared error under the marginal of the first endpoint. -/
def columnError (p : A → ℝ) (π : A → P) (k : A → ℝ) : ℝ :=
  ∑ a, p a * (k a - mean p π k (π a)) ^ 2

variable {p : A → ℝ} {J : A → H → ℝ} {π : A → P} {k : A → ℝ} {l : H → ℝ}
    {ε C : ℝ}

omit [Fintype P] in
lemma columnError_nonneg (hp : ∀ a, 0 ≤ p a) :
    0 ≤ columnError p π k :=
  Finset.sum_nonneg fun a _ => mul_nonneg (hp a) (sq_nonneg _)

lemma Through.error_eq_pairing (ht : Through p J k l) (hp : ∀ a, 0 ≤ p a) (π : A → P) :
    columnError p π k = ∑ a, ∑ h, J a h * (k a - mean p π k (π a)) * l h := by
  let r := fun a => k a - mean p π k (π a)
  have hc : (∑ a, p a * r a * mean p π k (π a)) = 0 :=
    residual_centered p π k hp (mean p π k)
  change (∑ a, p a * r a ^ 2) = ∑ a, ∑ h, J a h * r a * l h
  rw [← add_zero (∑ a, _), ← hc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc
    _ = p a * k a * r a := by unfold r; ring
    _ = _ := by
      rw [ht a, Finset.sum_mul]
      exact Finset.sum_congr rfl fun h _ => by ring

omit [Fintype P] in
lemma TestBound.scale (hb : TestBound p J π ε) {f : A → ℝ} {g : H → ℝ}
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hf : ∀ a, |f a| ≤ s) (hg : ∀ h, |g h| ≤ t) (hc : Centered p π f) :
    |∑ a, ∑ h, J a h * f a * g h| ≤ s * t * ε := by
  have hc' : Centered p π (fun a => f a / s) := by
    intro u
    have eq (a : A) : p a * (f a / s) * u (π a) = p a * f a * u (π a) / s := by ring
    simp_rw [eq, ← Finset.sum_div, hc u, zero_div]
  have h := hb _ (fun i => g i / t)
    (fun a => by rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, one_mul]; exact hf a)
    (fun i => by rw [abs_div, abs_of_pos ht, div_le_iff₀ ht, one_mul]; exact hg i) hc'
  have hst := mul_pos hs ht
  have eq (a : A) (i : H) :
      J a i * (f a / s) * (g i / t) = J a i * f a * g i / (s * t) := by ring
  simp_rw [eq, ← Finset.sum_div] at h
  rwa [abs_div, abs_of_pos hst, div_le_iff₀ hst, mul_comm ε] at h

/-- A uniform estimate for each column, before averaging over the distant
endpoint. -/
theorem TestBound.column_error_le (hb : TestBound p J π ε) (hp : ∀ a, 0 ≤ p a)
    (ht : Through p J k l) (hC : 0 < C)
    (hk : ∀ a, |k a| ≤ C) (hl : ∀ h, |l h| ≤ C) :
    columnError p π k ≤ 2 * C ^ 2 * ε := by
  have hr (a : A) : |k a - mean p π k (π a)| ≤ 2 * C :=
    (abs_sub _ _).trans ((add_le_add (hk a) (mean_abs_le p π k (π a) hp hC.le hk)).trans
      (by rw [two_mul]))
  rw [ht.error_eq_pairing hp π]
  refine (le_abs_self _).trans ((hb.scale (mul_pos zero_lt_two hC) hC hr hl
    (residual_centered p π k hp)).trans ?_)
  exact le_of_eq (by ring)

end UniqueCFT.Entropy.Transfer
end
