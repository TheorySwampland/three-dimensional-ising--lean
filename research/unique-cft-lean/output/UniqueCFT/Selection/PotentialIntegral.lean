module

public import UniqueCFT.Selection.Potential
public import UniqueCFT.Selection.PotentialBound
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! A differential upper estimate with an error controlled on average.
Integrating on unit intervals and using the lower slope gives an affine
prefix bound. This avoids evaluating a two-parameter improper integral. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter MeasureTheory Set
open scoped Topology Interval

variable {M Y : ℝ → ℝ} {T : ℕ} {e A B C D a : ℝ}

/-- A cofinal real-time bound is inherited by integer observations, with
at most one step of additional error. -/
theorem SlopeControl.cofinal_of_real (h : SlopeControl M T e) (he : 0 ≤ e)
    (hb : ∃ B : ℝ, ∃ᶠ t in atTop, M t ≤ B) : CofinalBound (sample M) := by
  obtain ⟨b, hfreq⟩ := hb
  refine ⟨b + e, (tendsto_nat_floor_atTop (α := ℝ)).frequently ?_⟩
  apply (hfreq.and_eventually ((eventually_ge_atTop (0 : ℝ)).and
    (tendsto_nat_floor_atTop.eventually (eventually_ge_atTop T)))).mono
  rintro t ⟨ht, h0, hT⟩
  have hstep := h.loss (Nat.cast_le.mpr hT) (Nat.floor_le h0)
  have h1 : t - ⌊t⌋₊ ≤ (1 : ℝ) := sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one t).le
  exact hstep.trans (add_le_add ht (mul_le_of_le_one_left he h1))

/-- Integrate on one unit interval. The bound on Y is postponed until
the sum over the intervals is formed. -/
theorem SlopeControl.unit_integral (h : SlopeControl M T e) (he : 0 ≤ e)
    {n : ℕ} (hn : T ≤ n)
    (hy : IntervalIntegrable Y volume n (n + 1))
    (hd : IntervalIntegrable (deriv M) volume n (n + 1))
    (hupper : ∀ t ∈ Icc (n : ℝ) (n + 1), M t ≤ C * (B + Y t + deriv M t)) :
    M n ≤ e + C * (B + (∫ t in (n : ℝ)..(n + 1), Y t) + (M (n + 1) - M n)) := by
  have ht : (T : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn1 : (n : ℝ) ≤ n + 1 := (lt_add_one _).le
  have hlow (t : ℝ) (ht' : t ∈ Icc (n : ℝ) (n + 1)) : M n - e ≤ M t := by
    have h1 : t - n ≤ (1 : ℝ) := sub_le_iff_le_add'.mpr ht'.2
    linarith only [h.loss ht ht'.1, mul_le_of_le_one_left he h1]
  have hb : IntervalIntegrable (fun _ => B) volume n (n + 1) := intervalIntegrable_const
  have hint := intervalIntegral.integral_mono_on hn1
    (intervalIntegrable_const (c := M n - e)) (((hb.add hy).add hd).const_mul C)
    (fun t hmem => (hlow t hmem).trans (hupper t hmem))
  have hdiff : ∀ t ∈ [[(n : ℝ), n + 1]], DifferentiableAt ℝ M t := by
    rw [uIcc_of_le hn1]
    exact fun _ hmem => h.diff _ (ht.trans hmem.1)
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hb.add hy) hd, intervalIntegral.integral_add hb hy,
    intervalIntegral.integral_const, intervalIntegral.integral_deriv_eq_sub hdiff hd,
    add_sub_cancel_left, one_smul, one_smul] at hint
  linarith only [hint]

/-- Convert a real-time comparison into an affine prefix-sum estimate.
The accumulated error needs an upper bound only at large integer times. -/
theorem SlopeControl.prefix_estimate (h : SlopeControl M T e) (he : 0 ≤ e) (hC : 0 ≤ C)
    (hy : ∀ᶠ n : ℕ in atTop, IntervalIntegrable Y volume a n)
    (hd : ∀ᶠ n : ℕ in atTop, IntervalIntegrable (deriv M) volume n (n + 1))
    (havg : ∀ᶠ n : ℕ in atTop, (∫ t in a..(n : ℝ), Y t) ≤ A + D * n)
    (hupper : ∀ᶠ t : ℝ in atTop, M t ≤ C * (B + Y t + deriv M t)) :
    ∃ H : ℝ, PrefixEstimate (sample M) H (e + C * B + C * D) C := by
  let u := fun n : ℕ => ∫ t in a..(n : ℝ), Y t
  refine prefix_estimate_of_increments (u := u) hC havg ?_
  obtain ⟨S, hS⟩ := eventually_atTop.mp hupper
  filter_upwards [eventually_ge_atTop T, hy, (tendsto_add_atTop_nat 1).eventually hy,
    hd, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop S)]
    with n hn hy₀ hy₁ hd' hsn
  have hu : IntervalIntegrable Y volume a (n + 1 : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hy₁
  have hi := hy₀.symm.trans hu
  have hunit := h.unit_integral he hn hi hd' (fun _ ht => hS _ (hsn.trans ht.1))
  have hadd := intervalIntegral.integral_add_adjacent_intervals hy₀ hi
  simp only [sample, u, Nat.cast_add, Nat.cast_one]
  rw [← hadd]
  linarith only [hunit]

/-- A differential comparison with accumulated error of at most linear
growth yields a cofinal upper bound for the sampled potential. -/
theorem SlopeControl.cofinal_of_average (h : SlopeControl M T e) (he : 0 ≤ e) (hC : 0 < C)
    (hp : PolynomialUpper (sample M))
    (hy : ∀ᶠ n : ℕ in atTop, IntervalIntegrable Y volume a n)
    (hd : ∀ᶠ n : ℕ in atTop, IntervalIntegrable (deriv M) volume n (n + 1))
    (havg : ∀ᶠ n : ℕ in atTop, (∫ t in a..(n : ℝ), Y t) ≤ A + D * n)
    (hupper : ∀ᶠ t : ℝ in atTop, M t ≤ C * (B + Y t + deriv M t)) :
    CofinalBound (sample M) := by
  obtain ⟨_, hsum⟩ := h.prefix_estimate he hC.le hy hd havg hupper
  exact hsum.cofinal_bound hC hp

end UniqueCFT.Selection
end
