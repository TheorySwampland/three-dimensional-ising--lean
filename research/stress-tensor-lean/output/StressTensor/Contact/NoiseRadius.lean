module

public import StressTensor.Contact.CoarseScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The first shell outside the cropped domain is at integer radius
floor(sM)+1. The signed gain dominates all three powers of the
enlargement M when the chosen margin is positive. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open Filter QFTModel.Ising3D
open scoped Topology

variable {ν : CriticalState} {o : Origin ν} {h a ω θ δ η M : ℝ} {s t : ℕ}

theorem Margin.noise (g : Margin o ω δ θ) (hω : ω < 1) :
    3 * ω < o.exponent * (1 - ω) := by
  have he := mul_lt_mul_of_pos_right g.gain (sub_pos.mpr hω)
  linarith only [he,g.cutoff]

theorem noise_width (hω : 0 < ω) (hη : 0 < η) (hg : 3*ω < η*(1-ω)) :
    ω < 1 := by
  by_contra! hh
  have he := mul_nonpos_of_nonneg_of_nonpos hη.le (sub_nonpos.mpr hh)
  linarith only [he,hω,hg]

def enclosure (s : ℕ) (M : ℝ) : ℕ := ⌊(s:ℝ)*M⌋₊ + 1

theorem enclosure_pos (s : ℕ) (M : ℝ) : 0 < enclosure s M := Nat.succ_pos _

theorem enclosure_le (hs : 0 < s) (hM : 1 ≤ M) :
    (enclosure s M:ℝ) ≤ 2*(s:ℝ)*M := by
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hp := one_le_mul_of_one_le_of_one_le hs' hM
  rw [enclosure,Nat.cast_add,Nat.cast_one]
  linarith only [hp,Nat.floor_le (zero_le_one.trans hp)]

theorem enclosure_size (ha : 0 < a) (hh : 2 ≤ h*a⁻¹) (hM : 1 ≤ M) :
    a * (enclosure (coarseSide h a⁻¹) M:ℝ) ≤ 4*M*h := by
  calc
    _ ≤ a * (2*(coarseSide h a⁻¹:ℝ)*M) :=
      mul_le_mul_of_nonneg_left (enclosure_le (coarseSide_pos _ _) hM) ha.le
    _ ≤ a * (2*(2*(h*a⁻¹))*M) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (coarseSide_bounds hh).2 (by norm_num))
        (zero_le_one.trans hM)) ha.le
    _ = _ := by field_simp; ring

def noisePrice (ω η h : ℝ) := 8 * (coarseCutoff ω h)^3 * (4 * coarseCutoff ω h * h)^η

theorem noise_price_limit (hg : 3*ω < η*(1-ω)) :
    Tendsto (noisePrice ω η) (𝓝[>] 0) (𝓝 0) := by
  have he := (Unit.Ratio.small_power (sub_pos.mpr hg)).const_mul (8 * 4^η)
  rw [mul_zero] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  change 0 < y at hy
  have hm : 0 < coarseCutoff ω y := Real.rpow_pos_of_pos hy _
  rw [noisePrice,mul_assoc 4,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity),
    ← Real.rpow_ofNat (coarseCutoff ω y) 3,coarseCutoff,← Real.rpow_mul hy.le,
    ← Real.rpow_add_one hy.ne',← Real.rpow_mul hy.le]
  rw [show η * (1 - ω) - 3 * ω = -ω * 3 + (-ω+1)*η by ring,Real.rpow_add hy]
  ring

theorem enclosure_price (ha : 0 < a) (hh : 2 ≤ h*a⁻¹) (hM : 1 ≤ coarseCutoff ω h)
    (hη : 0 < η) :
    let s := coarseSide h a⁻¹
    let t := enclosure s (coarseCutoff ω h)
    (s:ℝ)^(-3:ℝ) * ((t:ℝ)^3 * (a*t)^η) ≤ noisePrice ω η h := by
  intro s t
  have hs : 0 < (s:ℝ) := by unfold s; exact_mod_cast coarseSide_pos h a⁻¹
  have hp : (s:ℝ)^(-3:ℝ) * (t:ℝ)^3 ≤ 8 * (coarseCutoff ω h)^3 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (enclosure_le (coarseSide_pos h a⁻¹) hM) 3) (by positivity)).trans_eq ?_
    rw [Real.rpow_neg hs.le,Real.rpow_ofNat]
    change ((s:ℝ)^3)⁻¹ * (2*(s:ℝ)*coarseCutoff ω h)^3 = _
    field_simp
    norm_num
  rw [← mul_assoc]
  exact mul_le_mul hp (Real.rpow_le_rpow (by positivity) (enclosure_size ha hh hM) hη.le)
    (by positivity) (by have := zero_lt_one.trans_le hM; positivity)

end StressTensor.Contact
end
