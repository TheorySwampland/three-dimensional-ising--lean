module

public import UniqueCFT.Lattice.Report.Reach
import Mathlib.Analysis.SpecificLimits.Normed
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The initial exploration weight on a large cube decays geometrically.
Only sites within three layers of its exterior can contribute. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Reach

open Filter QFTModel.Ising3D Seam
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le box_card_cast)
open IsingI.Harnack (radius_triangle)

variable {n k : ℕ}

theorem box_charge (k n : ℕ) (z : Site) :
    charge k (box n) z ≤ 8 * (2 : ℝ) ^ (k+6) / 2 ^ n := by
  unfold charge
  split_ifs with h
  · positivity
  have ht : n ≤ latticeRadius z + 3 := by
    by_contra! hn
    apply h
    intro j hj
    have ht := radius_triangle j z 0
    rw [sub_zero, sub_zero] at ht
    exact mem_box_iff_latticeRadius_le.mpr (by omega)
  have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ht
  rw [pow_add] at hp
  rw [weight, div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (2 : ℝ) ^ (k+6))).trans_eq
    (by ring)

theorem box_budget (hn : k+5 ≤ n) :
    budget k (box n) (box n) ≤ 216 * (2 : ℝ) ^ (k+6) * ((n : ℝ)^3 / 2^n) := by
  have h : box (k+5) ⊆ box n := fun _ hx =>
    mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hx).trans hn)
  rw [budget, ite_eq_left h, zero_add]
  refine (Finset.sum_le_sum fun z _ => box_charge k n z).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have h₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
  have h₂ : ((box n).card : ℝ) ≤ (3*n : ℝ)^3 :=
    (box_card_cast n).le.trans (pow_le_pow_left₀ (by positivity) (by linarith only [h₁]) _)
  exact (mul_le_mul_of_nonneg_right h₂ (by positivity :
    0 ≤ 8 * (2 : ℝ) ^ (k+6) / 2 ^ n)).trans_eq (by ring)

theorem eventually_geometric (k : ℕ) : ∀ᶠ n in atTop,
    budget k (box n) (box n) ≤ 216 * (2 : ℝ) ^ (k+6) * (3/4 : ℝ)^n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1 : ℝ) < 3/2)
  filter_upwards [eventually_ge_atTop (k+5), h.eventually_le_const zero_lt_one] with n hn hp
  have hb : (n : ℝ)^3 ≤ (3/2 : ℝ)^n := by
    exact (div_le_one (by positivity : (0 : ℝ) < (3/2 : ℝ)^n)).mp hp
  refine (box_budget hn).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (div_le_div_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ 2^n)).trans_eq
    (by rw [← div_pow, show (3/2:ℝ)/2 = 3/4 by norm_num])

end UniqueCFT.Report.Reach
end
