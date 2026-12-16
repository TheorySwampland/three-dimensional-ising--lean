module

public import UniqueCFT.Lattice.Report.ReverseUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A strict contraction modulo constants for conditional expectation
of fine-letter readings on the entire reported coarse table. The
contraction rate is chosen before the block ratio and applies at every
step of every allowed orbit with the linear gain bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Filter Radial
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n M : ℕ} {B θ : ℝ} (w : Weight)

theorem Radial.Weight.forecast (hM : 2 ≤ M) (hw : 2 * (w.value * (3/4)) ^ M < 1)
    (hθ : 0 < θ) :
    ∀ᶠ m : ℕ in atTop,
      2 * w.value⁻¹ ^ (2*m) + Reach.budget (m/M+3) (box m) (box m) ≤ θ * w.value⁻¹ ^ m := by
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr w.pos.le) w.decay).const_mul 2).add (w.weighted_limit hM hw)
  rw [mul_zero, add_zero] at ht
  filter_upwards [ht.eventually_le_const hθ] with m hm
  have hp : 0 < w.value ^ m := pow_pos w.pos _
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [mul_add, mul_left_comm (w.value^m) 2, two_mul m, pow_add, ← mul_assoc (w.value^m),
    inv_pow, mul_inv_cancel₀ hp.ne', one_mul, mul_left_comm (w.value^m) θ,
    mul_inv_cancel₀ hp.ne', mul_one]
  simpa only [inv_pow] using hm

namespace Protocol

variable (P)

theorem reverse_modulus (hB : 0 < B) (hθ : 0 < θ) :
    ∀ᶠ n : ℕ in atTop, ∀ (hn : 0 < n) (t : ℝ), |t| ≤ B * n →
      ∀ s : ℕ, ∀ (W : Allowed P s) (V : Allowed P (s*n)), W.Follows V hn t →
        ∀ (a : P.menu.A) (f : (Site → P.menu.A) → ℝ), BoxUnit w f →
          ∀ m : ℕ, ∀ x y, (∀ j ∈ box m, x j = y j) →
            |W.reverse hn t V.slot a f x - W.reverse hn t V.slot a f y| ≤ θ * w.value⁻¹ ^ m := by
  obtain ⟨M,hM,hw⟩ := w.choose_block
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((w.forecast hM hw hθ).and (eventually_ge_atTop 16))
  have hp := inv_pos.mpr w.pos
  filter_upwards [eventually_ge_atTop (2*M), P.reverse_flat w hB (mul_pos hθ (pow_pos hp N))]
    with n hn' hflat hn t ht s W V h a f hf m x y hxy
  rcases le_total m N with hle|hle
  · exact (hflat hn t ht s W V h a f hf x y).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hp.le w.decay.le hle) hθ.le)
  obtain ⟨he,hm⟩ := hN m hle
  have hk : m/M + 2 ≤ m := by have := Weight.cutoff hM hm; omega
  refine le_of_tendsto (((h.reverse_limit a hf x).sub (h.reverse_limit a hf y)).abs)
    ((eventually_ge_atTop m).mono fun j hj => ?_)
  exact (h.middle a hf hk (Weight.owner_small hM hn' m) hxy hj hj).trans he

/-- Subtracting the value at a single reference table suffices. -/
theorem reverse_contracts (hB : 0 < B) (hθ : 0 < θ) :
    ∀ᶠ n : ℕ in atTop, ∀ (hn : 0 < n) (t : ℝ), |t| ≤ B * n →
      ∀ s : ℕ, ∀ (W : Allowed P s) (V : Allowed P (s*n)), W.Follows V hn t →
        ∀ (a : P.menu.A) (f : (Site → P.menu.A) → ℝ), BoxUnit w f →
          ∀ z : Site → P.menu.A, BoxUnit w (fun x =>
            (W.reverse hn t V.slot a f x - W.reverse hn t V.slot a f z) / θ) := by
  filter_upwards [P.reverse_flat w hB hθ, P.reverse_modulus w hB hθ]
    with n h₁ h₂ hn t ht s W V h a f hf z
  constructor
  · intro x
    rw [abs_div, abs_of_pos hθ, div_le_iff₀ hθ, one_mul]
    exact h₁ hn t ht s W V h a f hf x z
  · intro m x y hxy
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hθ,
      div_le_iff₀ hθ, mul_comm _ θ]
    exact h₂ hn t ht s W V h a f hf m x y hxy

end Protocol
end UniqueCFT.Report
end
