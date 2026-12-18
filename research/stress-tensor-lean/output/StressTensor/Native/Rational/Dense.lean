module

public import StressTensor.Affine.Rotated.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Odd-norm integer directions are dense up to multiplication by a
positive scalar. We round two coordinates to even integers and the
first to an odd integer, without a Diophantine approximation theorem. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native.Rational

open Filter QFTInfra.Foundation QFTModel.Ising3D
open scoped Topology

def normal (y : Point 2) (n : ℕ) : Site :=
  fun i => 2 * ⌊((n : ℝ) + 1) * y i⌋ + if i = 0 then 1 else 0

theorem odd_normal (y : Point 2) (n : ℕ) : Odd (∑ d, (normal y n d)^2) := by
  let k := fun i : Fin 3 => ⌊((n : ℝ) + 1) * y i⌋
  refine ⟨2 * ((k 0)^2 + (k 1)^2 + (k 2)^2 + k 0), ?_⟩
  norm_num [normal, k, Fin.sum_univ_succ]
  ring

def factor (n : ℕ) : ℝ := (2 * ((n : ℝ) + 1))⁻¹

theorem factor_pos (n : ℕ) : 0 < factor n := by unfold factor; positivity

def ray (y : Point 2) (n : ℕ) : Point 2 := factor n • latticePoint 1 (normal y n)

theorem error (y : Point 2) (n : ℕ) (d : Fin 3) :
    |ray y n d - y d| ≤ 1 / ((n : ℝ) + 1) := by
  have h₁ := Int.floor_le (((n : ℝ)+1)*y d)
  have h₂ := Int.lt_floor_add_one (((n : ℝ)+1)*y d)
  rw [abs_le]
  have hc : (0 : ℝ) ≤ ↑(if d = 0 then (1 : ℤ) else 0) ∧
      (↑(if d = 0 then (1 : ℤ) else 0) : ℝ) ≤ 1 := by split <;> norm_num
  simp only [ray, normal, factor, latticePoint, Pi.smul_apply, smul_eq_mul,
    Int.cast_add, Int.cast_mul, Int.cast_ofNat, one_mul]
  constructor <;> field_simp <;> linarith only [h₁, h₂, hc.1, hc.2]

theorem ray_tendsto (y : Point 2) : Tendsto (ray y) atTop (𝓝 y) := by
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_pi_nhds.mpr fun d => ?_
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => by rw [Real.dist_eq]; exact error y n d) ht

end StressTensor.Native.Rational
end
