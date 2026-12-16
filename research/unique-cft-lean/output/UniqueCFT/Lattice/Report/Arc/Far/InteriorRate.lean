module

public import UniqueCFT.Lattice.Report.Arc.Taper
public import UniqueCFT.Lattice.Report.Null.PowerRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A common interior radius for finitely shifted scale levels.
The two spare powers in the outer estimate absorb the interior cost
and give decay for every sufficiently slow integer scale. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open Filter
open Rigidity.Profile (base_one base_pos)
open scoped Topology

variable {b s Q d : ℕ} {K : ℝ}

theorem shift_tends (i j : ℕ) : Tendsto (fun k : ℕ => k+i+j) atTop atTop :=
  tendsto_atTop_mono (fun k => show k ≤ k+i+j by omega) tendsto_id

theorem divide_tends (d : ℕ) : Tendsto (fun k : ℕ => k/(d+1)) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (n*(d+1))] with k hk
  exact (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr hk

theorem radius_power (hb : 2 ≤ b) (hs : s ≤ d+1) (i j k : ℕ) :
    ((b:ℝ)^(k/(d+1)+i))^s ≤ (b:ℝ)^(k+i+j) * ((b:ℝ)^i)^s := by
  rw [pow_add,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← pow_mul]
  refine pow_le_pow_right₀ (base_one hb).le ?_
  exact ((Nat.mul_le_mul_left _ hs).trans (Nat.div_mul_le_self _ _)).trans (by omega)

theorem interior_shift_limit (hb : 2 ≤ b) (hK : 0 ≤ K) (F : ℕ → ℕ → ℝ)
    (h : ∀ᶠ n in atTop, ∀ r, ((b:ℝ)^n)^(Q+2) * |F n r| ≤
      K * ((b:ℝ)^n)^Q * ((b:ℝ)^r)^s) (hs : s ≤ d+1) (i j : ℕ) :
    Tendsto (fun k => F (k+i+j) (k/(d+1)+i)) atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (base_one hb)).comp (shift_tends i j)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_
    (tendsto_const_nhds.div_atTop ht (a := K * ((b:ℝ)^i)^s))
  filter_upwards [(shift_tends i j).eventually h] with k hk
  let H := (b:ℝ)^(k+i+j)
  have hp : 0 < H := pow_pos (base_pos hb) _
  have h₁ := (hk (k/(d+1)+i)).trans
    (mul_le_mul_of_nonneg_left (radius_power hb hs i j k) (mul_nonneg hK (pow_nonneg hp.le _)))
  change |F _ _| ≤ _ / H
  rw [le_div_iff₀ hp]
  apply le_of_mul_le_mul_left _ (pow_pos hp (Q+1))
  change H^(Q+2) * _ ≤ K * H^Q * (H * _) at h₁
  rw [pow_add,pow_two] at h₁
  rw [pow_succ]
  convert h₁ using 1 <;> ring

theorem interior_scale_decay {a : ℝ} (ha : 0 ≤ a) (hb : 2 ≤ b)
    (hd : a^(d+1) * (b:ℝ)^s < 1) (i j : ℕ) :
    Tendsto (fun k : ℕ => a^(k+i+j) * ((b:ℝ)^(k/(d+1)+i))^s) atTop (𝓝 0) := by
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hd).comp
    (divide_tends d)).mul_const (((b:ℝ)^i)^s)
  rw [zero_mul] at ht
  have ha' : a ≤ 1 := by
    by_contra! he
    exact hd.not_ge (one_le_mul_of_one_le_of_one_le (one_le_pow₀ he.le)
      (one_le_pow₀ (base_one hb).le))
  refine squeeze_zero (fun _ => by positivity) (fun k => ?_) ht
  change _ ≤ (a^(d+1) * (b:ℝ)^s)^(k/(d+1)) * _
  rw [pow_add (b:ℝ),mul_pow,mul_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← pow_mul a,pow_right_comm (b:ℝ)]
  have hm : (d+1)*(k/(d+1)) ≤ k+i+j :=
    (Nat.mul_div_le k (d+1)).trans (by omega)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha ha' hm) (by positivity)

end UniqueCFT.Report.Arc.Far
end
