module

public import UniqueCFT.Lattice.Report.ReverseTail
public import UniqueCFT.Lattice.Report.Radial.Read
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A weight strictly below the inverse screening ratio leaves room
for a fine truncation at twice the coarse test radius. The constants in
this trade are uniform over all sufficiently large block ratios. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Topology

namespace Reach

theorem variable_geometric :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, k+5 ≤ m →
      budget k (box m) (box m) ≤ 216 * (2 : ℝ)^(k+6) * (3/4 : ℝ)^m := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1 : ℝ) < 3/2)
  filter_upwards [h.eventually_le_const zero_lt_one] with m hm k hk
  have hb : (m : ℝ)^3 ≤ (3/2 : ℝ)^m := by
    exact (div_le_one (by positivity : (0 : ℝ) < (3/2 : ℝ)^m)).mp hm
  refine (box_budget hk).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (div_le_div_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ 2^m)).trans_eq
    (by rw [← div_pow, show (3/2:ℝ)/2 = 3/4 by norm_num])

theorem budget_limit (k : ℕ) : Tendsto (fun m => budget k (box m) (box m)) atTop (𝓝 0) := by
  apply squeeze_zero' (.of_forall fun _ => budget_nonneg _ _ _) (eventually_geometric k)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num)).const_mul (216 * (2:ℝ)^(k+6))

end Reach

namespace Radial.Weight

variable (w : Weight) {M m n : ℕ}

theorem cutoff (hM : 2 ≤ M) (hm : 16 ≤ m) : m/M + 3 + 5 ≤ m := by
  have h := (Nat.mul_le_mul_right (m/M) hM).trans (Nat.mul_div_le m M)
  omega

theorem owner_small (hM : 2 ≤ M) (hn : 2*M ≤ n) (m : ℕ) (j : Site) (hj : j ∈ box (2*m)) :
    Response.Block.owner n j ∈ box (m/M + 2) := by
  have h : m < M * (m/M + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have h₁ := Nat.mod_lt m (show 0 < M by omega)
    have h₂ := Nat.mod_add_div m M
    omega
  have h₀ : 2*m ≤ n * (m/M + 1) := by
    apply (Nat.mul_le_mul_left 2 h.le).trans
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hn
  exact owner_box (k := m/M + 1) (by omega) (mem_box_iff_latticeRadius_le.mpr
    ((mem_box_iff_latticeRadius_le.mp hj).trans h₀))

theorem choose_block :
    ∃ M : ℕ, 2 ≤ M ∧ 2 * (w.value * (3/4)) ^ M < 1 := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg w.pos.le (by norm_num : (0:ℝ) ≤ 3/4)) w.hi
  have hh := h.const_mul 2
  rw [mul_zero] at hh
  exact ((eventually_ge_atTop 2).and (hh.eventually_lt_const zero_lt_one)).exists

theorem weighted_limit (hM : 2 ≤ M) (hw : 2 * (w.value * (3/4)) ^ M < 1) :
    Tendsto (fun m : ℕ => w.value ^ m *
      Reach.budget (m/M + 3) (box m) (box m)) atTop (𝓝 0) := by
  have hm : 0 < M := by omega
  have hp := w.pos
  have ht : Tendsto (fun m : ℕ => m/M) atTop atTop :=
    tendsto_atTop.2 fun a => (eventually_ge_atTop (a*M)).mono fun _ h =>
      (Nat.le_div_iff_mul_le hm).mpr h
  have he := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hw).comp ht).const_mul
    (216 * (2:ℝ)^9)
  rw [mul_zero] at he
  refine squeeze_zero' (.of_forall fun m => mul_nonneg (pow_nonneg hp.le m)
    (Reach.budget_nonneg _ _ _)) ?_ he
  filter_upwards [Reach.variable_geometric, eventually_ge_atTop 16] with m hh h
  refine (mul_le_mul_of_nonneg_left (hh _ (cutoff hM h)) (pow_nonneg hp.le m)).trans ?_
  have hpow := pow_le_pow_of_le_one (show 0 ≤ w.value * (3/4) by positivity) w.hi.le
    (Nat.mul_div_le m M)
  calc
    _ = 216 * (2:ℝ)^9 * 2^(m/M) * (w.value * (3/4))^m := by
      rw [show m/M + 3 + 6 = m/M + 9 from rfl, pow_add, mul_pow]
      ring
    _ ≤ 216 * (2:ℝ)^9 * 2^(m/M) * (w.value * (3/4))^(M * (m/M)) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by simp only [Function.comp_apply, mul_pow, pow_mul, mul_assoc]

end Radial.Weight
end UniqueCFT.Report
end
