module

public import UniqueCFT.Observation.Cell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Elementary scale comparisons in the cell estimate. The Hölder loss is
retained even at the shortest cell width. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

/-- Each shell contributes at most the common lower power of its relative
separation and the size of the test on that shell. -/
theorem shell_gain {ρ u a b p : ℝ} (hρ : 0 < ρ) (hρu : ρ ≤ u)
    (hu : u ≤ 1) (ha : p ≤ a) (hb : p ≤ b) : (ρ / u) ^ a * u ^ b ≤ ρ ^ p := by
  have hpos := hρ.trans_le hρu
  calc
    _ ≤ (ρ / u) ^ p * u ^ p := mul_le_mul
      (Real.rpow_le_rpow_of_exponent_ge (div_pos hρ hpos) ((div_le_one hpos).mpr hρu) ha)
      (Real.rpow_le_rpow_of_exponent_ge hpos hu hb) (by positivity) (by positivity)
    _ = _ := by rw [← Real.mul_rpow (by positivity) hpos.le, div_mul_cancel₀ _ hpos.ne']

namespace Scale

variable (s : Scale)

/-- Size of an interface cell at the core radius, before the shell count. -/
def amplitude : ℝ := s.strength 1 * s.ratio ^ (1 + s.η)

/-- Deformation cost per unit of layer radius. -/
def distortion : ℝ :=
  s.M ^ 5 * s.L * s.N ^ s.δ * s.h ^ (1 - 2 * s.δ) / s.N

/-- The mixing gain after summing one layer, before its radial weight. -/
def gain : ℝ := s.M ^ 9 * s.N ^ (-s.η + s.δ) * s.h ^ (-s.δ)

theorem screen_pos : 0 < s.screen := div_pos
  (Real.rpow_pos_of_pos s.M_pos _) s.hh

theorem strength_pos {d : ℝ} (hd : 0 < d) : 0 < s.strength d :=
  mul_pos (mul_pos (pow_pos s.M_pos _) (Real.rpow_pos_of_pos (div_pos hd s.N_pos) _))
    (Real.rpow_pos_of_pos s.hh _)

theorem amplitude_pos : 0 < s.amplitude := mul_pos (s.strength_pos zero_lt_one)
  (Real.rpow_pos_of_pos s.ratio_pos _)

theorem distortion_pos : 0 < s.distortion :=
  div_pos (mul_pos (mul_pos (mul_pos (pow_pos s.M_pos _) s.L_pos)
    (Real.rpow_pos_of_pos s.N_pos _)) (Real.rpow_pos_of_pos s.hh _)) s.N_pos

theorem gain_pos : 0 < s.gain :=
  mul_pos (mul_pos (pow_pos s.M_pos _) (Real.rpow_pos_of_pos s.N_pos _))
    (Real.rpow_pos_of_pos s.hh _)

/-- Hölder loss at large radius is bounded by the loss in the core. -/
theorem strength_le {d : ℝ} (hd : 1 ≤ d) : s.strength d ≤ d * s.strength 1 := by
  have hd0 := zero_lt_one.trans_le hd
  have hpower : d ^ (1 - s.δ) ≤ d := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hd (sub_le_self (1 : ℝ) s.hδ)
  rw [show s.strength d = d ^ (1 - s.δ) * s.strength 1 from ?_]
  · exact mul_le_mul_of_nonneg_right hpower (s.strength_pos zero_lt_one).le
  · unfold strength
    rw [show d / s.N = d * (1 / s.N) from by ring,
      Real.mul_rpow hd0.le (div_nonneg zero_le_one s.N_pos.le)]
    ring

/-- The error from replacing the exact local parameter by the corrected
one is linear in layer radius after accounting for the Hölder loss. -/
theorem correction_le {d : ℝ} (hd : 1 ≤ d) :
    s.correction d ≤ d * s.distortion := by
  have hd0 := zero_lt_one.trans_le hd
  have hn := s.N_pos
  have hl := s.L_pos
  have hh := s.hh
  have hpow : (s.h ^ 2) ^ (1 - s.δ) / s.h = s.h ^ (1 - 2 * s.δ) := by
    rw [← Real.rpow_natCast_mul hh.le, ← Real.rpow_sub_one hh.ne']
    norm_num
    ring_nf
  have hdl : (d * s.L) ^ (1 - s.δ) ≤ d * s.L := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (one_le_mul_of_one_le_of_one_le hd s.hL) (sub_le_self (1 : ℝ) s.hδ)
  have hm := s.M_pos
  calc
    s.correction d =
        (d * s.L) ^ (1 - s.δ) * (s.M ^ 5 * s.N ^ s.δ * s.h ^ (1 - 2 * s.δ) / s.N) := by
      unfold correction
      rw [show d / s.N * s.L = d * s.L / s.N from by ring,
        Real.mul_rpow (by positivity) (sq_nonneg _), Real.div_rpow (by positivity) hn.le,
        Real.rpow_sub hn, Real.rpow_one, ← hpow, div_div_eq_mul_div]
      ring
    _ ≤ (d * s.L) * (s.M ^ 5 * s.N ^ s.δ * s.h ^ (1 - 2 * s.δ) / s.N) :=
      mul_le_mul_of_nonneg_right hdl (by positivity)
    _ = _ := by unfold distortion; ring

/-- At most N³ ordinary cells receive an extra factor M/N. The same cost
applies to the M N² exceptional cells where that factor is unavailable. -/
theorem counted_gain : s.N ^ 3 * (s.amplitude * s.ratio) ≤ s.gain := by
  have hn := s.N_pos
  have hm := s.M_pos
  have hh := s.hh
  have hb : s.M ^ s.η ≤ s.M ^ 2 := by
    simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le s.hM
      (s.hη.trans (by norm_num : (1 : ℝ) ≤ 2))
  calc
    _ = s.M ^ 7 * s.M ^ s.η * s.N ^ (-s.η + s.δ) * s.h ^ (-s.δ) := by
      unfold amplitude strength
      rw [Real.rpow_add s.ratio_pos, Real.rpow_one, Real.rpow_add hn, Real.rpow_neg hn.le,
        Real.rpow_sub (div_pos zero_lt_one hn), Real.rpow_one, Real.div_rpow zero_le_one hn.le,
        Real.one_rpow]
      unfold ratio
      rw [Real.div_rpow hm.le hn.le]
      field_simp
    _ ≤ s.M ^ 7 * s.M ^ 2 * s.N ^ (-s.η + s.δ) * s.h ^ (-s.δ) := by gcongr
    _ = s.gain := by unfold gain; ring

end Scale
end UniqueCFT.Observation
end
