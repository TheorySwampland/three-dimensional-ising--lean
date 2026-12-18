module

public import StressTensor.Mirror.Cubic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Sliding powers for the entire positive real half-line, with the
constants independent of the larger radius. The comparison uses only
the ratio at two and monotonicity of the exterior norm. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {f : ℝ → ℝ} {p q r t : ℝ}

private theorem dyadic_steps (hr : 0 < r)
    (h : ∀ s, r ≤ s → (2:ℝ)^p * f s ≤ f (2*s) ∧ f (2*s) ≤ (2:ℝ)^q * f s)
    (n : ℕ) :
    ((2:ℝ)^n)^p * f r ≤ f (2^n*r) ∧ f (2^n*r) ≤ ((2:ℝ)^n)^q * f r := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : r ≤ 2^n*r := le_mul_of_one_le_left hr.le (one_le_pow₀ (by norm_num))
    rw [pow_succ', Real.mul_rpow (by norm_num) (by positivity), mul_assoc, mul_assoc,
      Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
    exact ⟨(mul_le_mul_of_nonneg_left ih.1 (by positivity)).trans (h _ hs).1,
      (h _ hs).2.trans (mul_le_mul_of_nonneg_left ih.2 (by positivity))⟩

private theorem dyadic_compare (hp : p ≤ 0) (hq : q ≤ 0)
    (hr : 0 < r) (ht : r ≤ t) (hf : 0 < f r)
    (hm : ∀ s u, r ≤ s → s ≤ u → f u ≤ f s)
    (h : ∀ s, r ≤ s → (2:ℝ)^p * f s ≤ f (2*s) ∧ f (2*s) ≤ (2:ℝ)^q * f s) :
    (2:ℝ)^p * (t/r)^p ≤ f t / f r ∧ f t / f r ≤ (2:ℝ)^(-q) * (t/r)^q := by
  obtain ⟨n, hn, hu⟩ := exists_nat_pow_near ((one_le_div hr).mpr ht)
    (by norm_num : (1:ℝ) < 2)
  have hl := (le_div_iff₀ hr).mp hn
  have hh := (div_lt_iff₀ hr).mp hu
  have hn' : r ≤ 2^n*r := le_mul_of_one_le_left hr.le (one_le_pow₀ (by norm_num))
  have htr := div_pos (hr.trans_le ht) hr
  constructor
  · apply (le_div_iff₀ hf).mpr
    refine le_trans ?_ ((dyadic_steps hr h (n+1)).1.trans (hm _ _ ht hh.le))
    rw [pow_succ', Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) hn hp) (by positivity)) hf.le
  apply (div_le_iff₀ hf).mpr
  refine (hm _ _ hn' hl).trans ((dyadic_steps hr h n).2.trans ?_)
  have hi : (t/r)/2 ≤ 2^n := (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    (by rw [← pow_succ]; exact hu.le)
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), inv_mul_eq_div, ← Real.div_rpow htr.le
    (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos (by positivity) hi hq) hf.le

theorem sliding_of_ratio (hm : ∀ᶠ r : ℝ in atTop, 0 < f r ∧ ∀ t, r ≤ t → f t ≤ f r)
    (hl : Tendsto (fun r : ℝ => f (2*r) / f r) atTop (𝓝 (((2:ℝ)^3)⁻¹)))
    {ε : ℝ} (he : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ r : ℝ in atTop, ∀ t : ℝ, r ≤ t →
      c * (t/r)^(-3-ε) ≤ f t / f r ∧ f t / f r ≤ C * (t/r)^(-3+ε) := by
  let p := -3-ε
  let q := min (-3+ε) (-1:ℝ)
  have hp : p < -3 := by unfold p; linarith
  have hq : -3 < q := lt_min (by linarith) (by norm_num)
  have hi : q ≤ 0 := (min_le_right _ _).trans (by norm_num)
  have hu : ((2:ℝ)^3)⁻¹ = (2:ℝ)^(-3:ℝ) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_ofNat]
  rw [hu] at hl
  have h₁ := hl.eventually_const_lt (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hp)
  have h₂ := hl.eventually_lt_const (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hq)
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hm.and (h₁.and h₂))
  refine ⟨2^p, 2^(-q), by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop R, eventually_gt_atTop (0:ℝ)] with r hr hr' t ht

  have h := dyadic_compare (f := f) (p := p) (q := q) (by linarith) hi hr' ht
    (hR _ hr).1.1 (fun s u hs hsu => (hR _ (hr.trans hs)).1.2 _ hsu)
    (fun s hs => by
      obtain ⟨⟨hpos, _⟩, h₁, h₂⟩ := hR _ (hr.trans hs)
      exact ⟨((lt_div_iff₀ hpos).mp h₁).le, ((div_lt_iff₀ hpos).mp h₂).le⟩)
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ((one_le_div hr').mpr ht) (min_le_left _ _))
    (by positivity))⟩

end StressTensor.Mirror
end
