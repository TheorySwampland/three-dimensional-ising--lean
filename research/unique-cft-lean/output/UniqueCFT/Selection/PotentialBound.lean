module

public import UniqueCFT.Selection.Excursion
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-! Cofinal bounds from averages.
For a sampled potential, a prefix-sum estimate with a terminal error
proportional to the last value forces arbitrarily late bounded values.
An upper polynomial growth estimate excludes the exponentially growing
alternative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter Finset
open scoped Topology

/-- A polynomial upper bound is needed only near infinity. -/
def PolynomialUpper (m : ℕ → ℝ) : Prop :=
  ∃ (K : ℝ) (d : ℕ), ∀ᶠ n : ℕ in atTop, m n ≤ K * (n : ℝ) ^ d

/-- The prefix sum may exceed a linear function of time by a constant
times the value at the right endpoint. -/
def PrefixEstimate (m : ℕ → ℝ) (A B C : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∑ i ∈ range n, m i ≤ A + B * n + C * m n

variable {m : ℕ → ℝ} {A B C : ℝ}

/-- The excess over the affine bound multiplies by at least q at each
step. Any positive excess therefore contradicts polynomial growth. -/
private theorem eventually_nonpos_of_growth {D : ℕ → ℝ} {q : ℝ}
    (hq : 1 < q) (hstep : ∀ᶠ n : ℕ in atTop, q * D n ≤ D (n + 1))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, D n / q ^ n < ε) :
    ∀ᶠ n : ℕ in atTop, D n ≤ 0 := by
  have hpos : 0 < q := zero_lt_one.trans hq
  obtain ⟨N, hN⟩ := eventually_atTop.mp hstep
  refine eventually_atTop.mpr ⟨N, ?_⟩
  intro n hn
  by_contra! hdn
  obtain ⟨k, hk, hkn⟩ := ((hsmall _ (div_pos hdn (pow_pos hpos n))).and_eventually
    (eventually_ge_atTop n)).exists
  apply hk.not_ge
  clear hk
  induction k, hkn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine ih.trans ?_
    rw [pow_succ, div_le_div_iff₀ (pow_pos hpos _) (mul_pos (pow_pos hpos _) hpos)]
    calc
      D k * (q ^ k * q) = q * D k * q ^ k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hN k (hn.trans hk)) (pow_pos hpos _).le

/-- Eliminate the terminal error in the prefix bound by applying a
geometric comparison to the excess of the partial sums. -/
theorem PrefixEstimate.sum_le (h : PrefixEstimate m A B C) (hC : 0 < C)
    (hp : PolynomialUpper m) :
    ∀ᶠ n : ℕ in atTop, ∑ i ∈ range n, m i ≤ A + B * n + C * B := by
  let D := fun n : ℕ => (∑ i ∈ range n, m i) - (A + B * n + C * B)
  let q := 1 + C⁻¹
  have hq : 1 < q := lt_add_of_pos_right _ (inv_pos.mpr hC)
  have hd : ∀ᶠ n : ℕ in atTop, D n ≤ C * (m n - B) := by
    filter_upwards [h] with n hn
    unfold D
    linarith only [hn]
  have hstep : ∀ᶠ n : ℕ in atTop, q * D n ≤ D (n + 1) := by
    filter_upwards [hd] with n hn
    have hdiv : D n / C ≤ m n - B := (div_le_iff₀ hC).mpr (by rwa [mul_comm])
    have hrec : D (n + 1) = D n + (m n - B) := by
      simp only [D, sum_range_succ, Nat.cast_add, Nat.cast_one]
      ring
    rw [hrec, show q = 1 + C⁻¹ from rfl, add_mul, one_mul, ← div_eq_inv_mul]
    exact add_le_add_right hdiv _
  obtain ⟨K, d, hK⟩ := hp
  have hupper : Tendsto (fun n : ℕ => C * (K * (n : ℝ) ^ d - B) / q ^ n) atTop (𝓝 0) := by
    have h₁ := (tendsto_pow_const_div_const_pow_of_one_lt d hq).const_mul K
    have h₂ := (tendsto_pow_const_div_const_pow_of_one_lt 0 hq).const_mul B
    simpa only [pow_zero, ← mul_div_assoc, mul_one, mul_zero, sub_self, ← sub_div] using
      (h₁.sub h₂).const_mul C
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∃ᶠ n : ℕ in atTop, D n / q ^ n < ε := by
    apply Eventually.frequently
    filter_upwards [hd, hK, hupper.eventually (gt_mem_nhds hε)] with n hn hk hu
    have hd' := hn.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hk B) hC.le)
    exact (div_le_div_of_nonneg_right hd' (pow_pos (zero_lt_one.trans hq) n).le).trans_lt hu
  filter_upwards [eventually_nonpos_of_growth hq hstep hsmall] with n hn
  exact sub_nonpos.mp hn

/-- The resulting uniform upper bound on averages produces arbitrarily
late values below every number strictly above the linear coefficient. -/
theorem PrefixEstimate.frequently_le (h : PrefixEstimate m A B C) (hC : 0 < C)
    (hp : PolynomialUpper m) {b : ℝ} (hb : B < b) :
    ∃ᶠ n in atTop, m n ≤ b := by
  by_contra hbad
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((h.sum_le hC hp).and (not_frequently.mp hbad))
  let D := fun n : ℕ => (∑ i ∈ range n, m i) - (A + B * n + C * B)
  have hs : LowerSlope D N (B - b) := by
    intro n hn
    have hgt := lt_of_not_ge (hN n hn).2
    simp only [D, sum_range_succ, Nat.cast_add, Nat.cast_one]
    linarith only [hgt]
  obtain ⟨k, hk⟩ := exists_nat_gt (-D N / (b - B))
  have hbig := (div_lt_iff₀ (sub_pos.mpr hb)).mp hk
  have hneg : D (N + k) ≤ 0 := sub_nonpos.mpr (hN (N + k) (Nat.le_add_right _ _)).1
  have hstep := hs.accumulate le_rfl (Nat.le_add_right N k)
  rw [Nat.add_sub_cancel_left] at hstep
  linarith only [hbig, hneg, hstep]

/-- The averaged estimate is enough to apply the excursion theorem. -/
theorem PrefixEstimate.cofinal_bound (h : PrefixEstimate m A B C) (hC : 0 < C)
    (hp : PolynomialUpper m) : CofinalBound m :=
  ⟨B + 1, h.frequently_le hC hp (lt_add_one B)⟩

/-- Transfer a cofinal upper bound from a dominating table. The time
after which domination holds is allowed to depend on the smaller table. -/
theorem CofinalBound.mono {u : ℕ → ℝ} (h : CofinalBound m) (hu : u ≤ᶠ[atTop] m) :
    CofinalBound u := by
  obtain ⟨B, hB⟩ := h
  exact ⟨B, (hB.and_eventually hu).mono fun _ h' => h'.2.trans h'.1⟩

/-- A one-step bound with an accumulated error growing at most linearly
gives the affine prefix estimate. Initial terms enter only the intercept. -/
theorem prefix_estimate_of_increments {u : ℕ → ℝ} {D F : ℝ} (hC : 0 ≤ C)
    (hu : ∀ᶠ n : ℕ in atTop, u n ≤ A + D * n)
    (h : ∀ᶠ n : ℕ in atTop,
      m n ≤ F + C * ((u (n + 1) - u n) + (m (n + 1) - m n))) :
    ∃ H : ℝ, PrefixEstimate m H (F + C * D) C := by
  let W := fun n : ℕ => (∑ i ∈ range n, m i) - F * n - C * (u n + m n)
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have hstep (n : ℕ) (hn : N ≤ n) : W (n + 1) ≤ W n := by
    simp only [W, sum_range_succ, Nat.cast_add, Nat.cast_one]
    linarith only [hN n hn]
  have hbound (n : ℕ) (hn : N ≤ n) : W n ≤ W N := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (hstep n hn).trans ih
  refine ⟨W N + C * A, ?_⟩
  unfold PrefixEstimate
  filter_upwards [eventually_ge_atTop N, hu] with n hn hnu
  have h₁ := hbound n hn
  unfold W at h₁ ⊢
  linarith only [h₁, mul_le_mul_of_nonneg_left hnu hC]

end UniqueCFT.Selection
end
