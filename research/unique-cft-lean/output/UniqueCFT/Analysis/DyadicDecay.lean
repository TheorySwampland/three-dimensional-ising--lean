module

public import UniqueCFT.Analysis.Dyadic

/-! Extrapolating a strict dyadic contraction on a tail to a sliding
power on all radii. The contracted observable need only be comparable
to an antitone function. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Dyadic

open Filter
open scoped Topology

variable {H q : ℝ → ℝ} {p θ r R m c C : ℝ}

/-- A strict improvement over halving gives a contraction with exponent
strictly above one and below any prescribed upper exponent. -/
theorem contraction_exponent (hθ : θ < 1) (hm : 1 < m) :
    ∃ p : ℝ, 1 < p ∧ p < m ∧ (2 : ℝ) ^ p * θ ≤ 2 := by
  have ht : Tendsto (fun x : ℝ => (2 : ℝ) ^ x * θ) (𝓝[>] 1) (𝓝 (2 * θ)) := by
    simpa only [Real.rpow_one] using
      (((Real.continuous_const_rpow (a := 2) (by norm_num)).continuousWithinAt
        (x := 1) (s := Set.Ioi 1)).tendsto.mul_const θ)
  obtain ⟨p, hp, h⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hm)).and
    (ht.eventually_le_const (show 2 * θ < 2 by linarith))).exists
  exact ⟨p, hp.1, hp.2, h⟩

/-- Iterate a decay estimate without assuming monotonicity of the observable. -/
theorem iterate_decay {a L : ℝ} (hL : 0 ≤ L)
    (hd : ∀ x, a ≤ x → L * H (2 * x) ≤ H x) (hr : 0 ≤ r) (ha : a ≤ r) (n : ℕ) :
    L ^ n * H (2 ^ n * r) ≤ H r := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hr' : r ≤ 2 ^ n * r :=
      le_mul_of_one_le_left hr (one_le_pow₀ (by norm_num))
    rw [pow_succ, mul_assoc, pow_succ', mul_assoc (2 : ℝ)]
    exact (mul_le_mul_of_nonneg_left (hd _ (ha.trans hr')) (pow_nonneg hL n)).trans ih

/-- An eventually valid sliding power for an antitone positive function
extends down to radius one by increasing the comparison constant once. -/
theorem extend_decay {a : ℝ} (ha : 1 ≤ a) (hmono : Antitone q)
    (hq : ∀ x, 1 ≤ x → 0 ≤ q x) (hp : 0 ≤ p)
    (h : ∀ x y, a ≤ x → x ≤ y → (y / x) ^ p * q y ≤ C * q x) :
    ∃ A : ℝ, 0 < A ∧ ∀ r R, 1 ≤ r → r ≤ R → q R ≤ A * (r / R) ^ p * q r := by
  have ha0 := zero_lt_one.trans_le ha
  have hap := Real.rpow_pos_of_pos ha0 p
  refine ⟨a ^ p * max 1 C, by positivity, fun r R hr hrR => ?_⟩
  have hr0 := zero_lt_one.trans_le hr
  have hR0 := hr0.trans_le hrR
  have hratio := Real.rpow_pos_of_pos (div_pos hR0 hr0) p
  have hqR := hq _ (hr.trans hrR)
  rw [← inv_div R, Real.inv_rpow (by positivity), ← div_eq_mul_inv,
    div_mul_eq_mul_div, le_div_iff₀ hratio, mul_comm (q R)]
  rcases le_total R (a * r) with hsmall | hlarge
  · have hx := Real.rpow_le_rpow (div_nonneg hR0.le hr0.le)
      ((div_le_iff₀ hr0).mpr hsmall) hp
    exact mul_le_mul (hx.trans (le_mul_of_one_le_right hap.le (le_max_left _ _)))
      (hmono hrR) hqR (by positivity)
  · have har : a ≤ a * r := le_mul_of_one_le_right ha0.le hr
    have hra : r ≤ a * r := le_mul_of_one_le_left hr0.le ha
    calc
      _ = a ^ p * ((R / (a * r)) ^ p * q R) := by
        rw [← mul_assoc, ← Real.mul_rpow ha0.le (by positivity)]
        congr 2
        field_simp
      _ ≤ a ^ p * (C * q (a * r)) := mul_le_mul_of_nonneg_left (h _ _ har hlarge) hap.le
      _ ≤ a ^ p * (max 1 C * q r) := mul_le_mul_of_nonneg_left
        (mul_le_mul (le_max_right _ _) (hmono hra) (hq _ (ha.trans har)) (by positivity)) hap.le
      _ = _ := (mul_assoc _ _ _).symm

/-- Strict shrinkage of a comparable positive observable at large radii
forces a sliding upper power for the original function at every radius. -/
theorem upper_power_of_contraction (hmono : Antitone q)
    (hq : ∀ x, 1 ≤ x → 0 ≤ q x) (hc : 0 < c)
    (hθ : θ < 1) (hm : 1 < m) (h : ∀ᶠ x in atTop, c * q x ≤ H x ∧ H x ≤ C * q x ∧
      2 * H (2 * x) ≤ θ * H x) :
    ∃ p A : ℝ, 1 < p ∧ p < m ∧ 0 < A ∧
      ∀ r R, 1 ≤ r → r ≤ R → q R ≤ A * (r / R) ^ p * q r := by
  obtain ⟨p, hp, hpm, hpow⟩ := contraction_exponent hθ hm
  obtain ⟨a, ha⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and h)
  have ha1 := (ha a le_rfl).1
  have h2p : 0 < (2 : ℝ) ^ p := by positivity
  have hd (x : ℝ) (hx : a ≤ x) : (2 : ℝ) ^ p * H (2 * x) ≤ H x := by
    obtain ⟨h₁, hl, _, hstep⟩ := ha x hx
    have hH := (mul_nonneg hc.le (hq x h₁)).trans hl
    linarith only [mul_le_mul_of_nonneg_left hstep h2p.le,
      mul_le_mul_of_nonneg_right hpow hH]
  have htail (r R : ℝ) (hr : a ≤ r) (hrR : r ≤ R) :
      (R / r) ^ p * q R ≤ (2 ^ p * C / c) * q r := by
    have hr1 := ha1.trans hr
    have hr0 := zero_lt_one.trans_le hr1
    obtain ⟨n, hn, hu⟩ := bracket hr0 hrR (zero_le_one.trans hp.le) (le_refl _)
    have hmid : a ≤ 2 ^ n * r := hr.trans
      (le_mul_of_one_le_left hr0.le (one_le_pow₀ (by norm_num)))
    have hsmall := (ha _ hmid).2.1
    have hmono' := mul_le_mul_of_nonneg_left (hmono hn) hc.le
    have hi := iterate_decay h2p.le hd hr0.le hr n
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    calc
      _ = (R / r) ^ p * (c * q R) := by ring
      _ ≤ 2 ^ p * (2 ^ p) ^ n * H (2 ^ n * r) :=
        mul_le_mul hu (hmono'.trans hsmall) (mul_nonneg hc.le (hq _ (hr1.trans hrR))) (by positivity)
      _ = 2 ^ p * ((2 ^ p) ^ n * H (2 ^ n * r)) := mul_assoc _ _ _
      _ ≤ 2 ^ p * (C * q r) := mul_le_mul_of_nonneg_left
        (hi.trans (ha _ hr).2.2.1) h2p.le
      _ = _ := (mul_assoc _ _ _).symm
  obtain ⟨A, hA, hA'⟩ := extend_decay ha1 hmono hq (zero_le_one.trans hp.le)
    htail
  exact ⟨p, A, hp, hpm, hA, hA'⟩

end UniqueCFT.Dyadic
end
