module

public import UniqueCFT.Observation.Collision.Power
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dyadic widths and their cutoff-independent sums

Only the upper cutoff `l` and the exponent `γ` enter the constants.
A positive separation cutoff is used solely to choose a finite number
of levels.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Collision

open Filter Topology

/-- Local length and the upper exponent for the spin profile. -/
structure Regime where
  γ : ℝ
  l : ℝ
  subcritical : γ < 3 / 4
  pos : 0 < l
  small : l ≤ 1

/-- Geometric loss at a dyadic level. -/
def decay (p : ℝ) (i : ℕ) : ℝ := (((2 : ℝ)⁻¹) ^ p) ^ i

/-- Infinite sum of the dyadic loss at a positive exponent. -/
def series (p : ℝ) : ℝ := (1 - ((2 : ℝ)⁻¹) ^ p)⁻¹

theorem decay_nonneg (p : ℝ) (i : ℕ) : 0 ≤ decay p i := by
  unfold decay
  positivity

theorem decay_lt_one {p : ℝ} (hp : 0 < p) : ((2 : ℝ)⁻¹) ^ p < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) hp

theorem series_pos {p : ℝ} (hp : 0 < p) : 0 < series p :=
  inv_pos.mpr (sub_pos.mpr (decay_lt_one hp))

theorem sum_decay_le {p : ℝ} (hp : 0 < p) (N : ℕ) :
    ∑ i : Fin N, decay p i ≤ series p := by
  rw [Fin.sum_univ_eq_sum_range (decay p)]
  unfold decay series
  rw [← one_div (1 - ((2 : ℝ)⁻¹) ^ p), le_div_iff₀ (sub_pos.mpr (decay_lt_one hp)), mul_comm, mul_neg_geom_sum]
  exact sub_le_self _ (by positivity)

namespace Regime

variable (s : Regime)

/-- Width of the level with index `i`. -/
def width (i : ℕ) : ℝ := s.l * ((2 : ℝ)⁻¹) ^ i

/-- Contribution of the remaining unrestricted labels. -/
def residual (n : ℕ) : ℝ := s.l ^ (kappa s.γ * n)

/-- Target width dependence for a derivative with `n` labels. -/
def target (n : ℕ) : ℝ := s.l ^ (kappa s.γ * n - 1)

theorem width_pos (i : ℕ) : 0 < s.width i :=
  mul_pos s.pos (by positivity)

theorem target_pos (n : ℕ) : 0 < s.target n := Real.rpow_pos_of_pos s.pos _

theorem residual_pos (n : ℕ) : 0 < s.residual n := Real.rpow_pos_of_pos s.pos _

@[simp] theorem width_zero : s.width 0 = s.l := by simp [width]

theorem width_succ (i : ℕ) : s.width (i + 1) = s.width i / 2 := by
  rw [width, width, pow_succ, ← mul_assoc, div_eq_mul_inv]

theorem width_antitone : Antitone s.width := by
  apply antitone_nat_of_succ_le
  intro i
  rw [width_succ]
  exact half_le_self (s.width_pos i).le

theorem width_tendsto : Tendsto s.width atTop (𝓝 0) := by
  unfold width
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
      (by norm_num)).const_mul s.l

/-- A finite cutoff suffices for all separations above a fixed threshold.
The width at the chosen level is within a factor of two of the distance. -/
theorem finite_cover {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ d : ℝ, ε ≤ d → d ≤ s.l →
      ∃ i : Fin N, s.width i / 2 < d ∧ d ≤ s.width i := by
  obtain ⟨N, hN⟩ := (s.width_tendsto.eventually (gt_mem_nhds hε)).exists
  refine ⟨N, fun d hd hl => ?_⟩
  have h : ∃ j, s.width j < d := ⟨N, hN.trans_le hd⟩
  have hmin := Nat.find_spec h
  have hle : Nat.find h ≤ N := Nat.find_min' h (hN.trans_le hd)
  generalize hj : Nat.find h = j at hmin hle
  cases j with
  | zero => simp only [width_zero] at hmin; exact (not_lt_of_ge hl hmin).elim
  | succ j =>
    refine ⟨⟨j, hle⟩, ?_, ?_⟩
    · exact (s.width_succ j).symm.trans_lt hmin
    · exact not_lt.mp (Nat.find_min h (show j < Nat.find h by omega))

theorem width_rpow (i : ℕ) (p : ℝ) :
    s.width i ^ p = s.l ^ p * decay p i := by
  rw [width, Real.mul_rpow s.pos.le (by positivity), decay,
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹), mul_comm (i : ℝ),
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2⁻¹)]

theorem target_mul_residual (k m : ℕ) :
    s.target k * s.residual m = s.target (k + m) := by
  rw [target, residual, target, ← Real.rpow_add s.pos, Nat.cast_add]
  congr 1
  ring

theorem beta_pos : 0 < beta s.γ := Collision.beta_pos s.subcritical

theorem kappa_pos : 0 < kappa s.γ := Collision.kappa_pos s.subcritical

end Regime
end UniqueCFT.Observation.Collision
end
