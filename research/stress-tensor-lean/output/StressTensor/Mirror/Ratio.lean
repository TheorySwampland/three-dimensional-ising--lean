module

public import StressTensor.Mirror.Iteration
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-!
# Uniform approximation at all real radii from fixed-ratio contraction

The constants are independent of the initial radius and of both input
observables. No passage to integer radii or to a subsequence is needed.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The ratio β for decay by a power p on a block of size B. -/
def blockRate (B p : ℝ) : ℝ := (B ^ p)⁻¹

/-- Conversion of the tail constant to an all-radius estimate. -/
def powerFactor (B α p : ℝ) : ℝ := (1 + tailFactor α (blockRate B p)) * B ^ p

variable {r t B α p : ℝ}

theorem blockRate_pos (hB : 1 < B) (p : ℝ) : 0 < blockRate B p :=
  inv_pos.mpr (Real.rpow_pos_of_pos (zero_lt_one.trans hB) p)

theorem powerFactor_pos (hB : 1 < B) (hgap : blockRate B p < α) :
    0 < powerFactor B α p :=
  mul_pos (add_pos one_pos (tailFactor_pos (blockRate_pos hB p).le hgap))
    (Real.rpow_pos_of_pos (zero_lt_one.trans hB) p)

/-- Conversion at a single block. A fresh constant absorbs the endpoints. -/
theorem interpolate_block (hr : 0 < r) (hB : 1 < B) (hp : 0 ≤ p)
    (ht : r ≤ t) {n : ℕ} (hu : t / r < B ^ (n + 1)) :
    blockRate B p ^ n ≤ B ^ p * (r / t) ^ p := by
  have hb := zero_lt_one.trans hB
  have ht' := hr.trans_le ht
  have hr' : (B ^ n)⁻¹ ≤ B * (r / t) := by
    rw [← mul_div_assoc, le_div_iff₀ ht', inv_mul_le_iff₀ (pow_pos hb _)]
    rw [pow_succ] at hu
    exact ((div_lt_iff₀ hr).mp hu).le.trans_eq (mul_assoc _ _ _)
  have he : blockRate B p ^ n = ((B ^ n)⁻¹) ^ p := by
    rw [blockRate, inv_pow, Real.inv_rpow (pow_nonneg hb.le _), ← Real.rpow_natCast_mul hb.le,
      ← Real.rpow_mul_natCast hb.le, mul_comm p]
  rw [he, ← Real.mul_rpow hb.le (div_nonneg hr.le ht'.le)]
  exact Real.rpow_le_rpow (by positivity) hr' hp

/-- A uniform rank-one approximation from the block-scale residual fit.
For the stress channel use p = 3 + δ with δ positive. -/
theorem fixed_coefficient (P Y : ℝ → E) (hr : 0 < r) (hB : 1 < B) (hp : 0 ≤ p)
    (hgap : blockRate B p < α) (hy : 0 < ‖Y r‖)
    (hret : ∀ t : ℝ, r ≤ t → α * ‖Y t‖ ≤ ‖Y (B*t)‖)
    (hmono : ∀ s t : ℝ, r ≤ s → s ≤ t → ∀ c : ℝ,
      ‖P t - c • Y t‖ ≤ ‖P s - c • Y s‖)
    (hfit : ∀ t : ℝ, r ≤ t → ∀ c : ℝ, ∃ d : ℝ,
      ‖P (B*t) - d • Y (B*t)‖ ≤ blockRate B p * ‖P t - c • Y t‖) :
    ∃ c : ℝ, |c| * ‖Y r‖ ≤ tailFactor α (blockRate B p) * ‖P r‖ ∧
      ∀ t : ℝ, r ≤ t → ‖P t - c • Y t‖ ≤ powerFactor B α p * (r / t) ^ p * ‖P r‖ := by
  let s (n : ℕ) := B ^ n * r
  have h₀ : s 0 = r := by simp [s]
  have hlow (n : ℕ) : r ≤ s n := le_mul_of_one_le_left hr.le (one_le_pow₀ hB.le)
  have hstep (n : ℕ) : s (n + 1) = B * s n := by simp only [s, pow_succ', mul_assoc]
  have hinc (n : ℕ) : s n ≤ s (n + 1) := by
    rw [hstep]
    exact le_mul_of_one_le_left (hr.le.trans (hlow n)) hB.le
  have hb := (blockRate_pos hB p).le
  obtain ⟨c, hc, he⟩ := fixed_discrete (fun n => P (s n)) (fun n => Y (s n)) hb hgap
    (by rwa [h₀])
    (fun n => by rw [hstep]; exact hret _ (hlow n))
    (fun n => hmono _ _ (hlow n) (hinc n))
    (fun n => by rw [hstep]; exact hfit _ (hlow n))
  rw [h₀] at hc
  refine ⟨c, hc, fun t ht => ?_⟩
  obtain ⟨n, hl, hu⟩ := exists_nat_pow_near ((one_le_div hr).mpr ht) hB
  have h := he n
  rw [h₀] at h
  refine ((hmono _ t (hlow n) ((le_div_iff₀ hr).mp hl) c).trans h).trans ?_
  rw [powerFactor, mul_assoc (1 + tailFactor α (blockRate B p)) (B ^ p) ((r / t)^p)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (interpolate_block hr hB hp ht hu)
      (add_nonneg one_pos.le (tailFactor_pos hb hgap).le)) (norm_nonneg (P r))

end StressTensor.Mirror
end
