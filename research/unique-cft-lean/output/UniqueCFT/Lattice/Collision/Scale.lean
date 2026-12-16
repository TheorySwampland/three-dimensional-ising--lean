module

public import UniqueCFT.Lattice.Collision.Triple
public import UniqueCFT.Lattice.Wiring.Axial
import IsingI.WireBound.Absorb
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Lattice units for collision bounds

The sliding exponent is the same exponent used to calibrate the auxiliary
Gaussian doses. A single dilation constant accounts for integer rounding
and for all changes between fixed-proportion subboxes.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Lattice.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.BoxHit

/-- Magnetic normalization at resolution `R`. -/
def unit (ν : CriticalState) (R : ℝ) : ℝ := (Real.sqrt (axialCorrelation ν ⌊R⌋₊))⁻¹

theorem unit_pos (ν : CriticalState) (R : ℝ) : 0 < unit ν R :=
  inv_pos.mpr (Wiring.sqrt_axial_pos ν _)

/-- A radius admitting comparison with a width in physical units. -/
structure Fits (L R w : ℝ) (r : ℕ) : Prop where
  width : 0 < w
  pos : 0 < r
  below : (r : ℝ) ≤ R
  lower : w * R ≤ L * r

/-- Conversion of density and radius ratios at all the scales used by
the collision estimate. -/
structure Calibration (ν : CriticalState) (γ L : ℝ) where
  large : 1 ≤ L
  K : ℝ
  pos : 0 < K
  arm : ∀ {R w : ℝ} {r : ℕ}, Fits L R w r →
    unit ν R * Real.sqrt (density ν r) ≤ K * w ^ (-γ)
  M : ℝ
  cmp_pos : 0 < M
  compare : ∀ {r s : ℕ}, 0 < r → r ≤ s → (s : ℝ) ≤ L * r →
    Real.sqrt (density ν r) ≤ M * Real.sqrt (density ν s)

variable {ν : CriticalState} {γ L A R w : ℝ} {r s t : ℕ}

theorem calibration_of_sliding (hγ : 0 < γ) (hL : 1 ≤ L) (hA : 0 < A)
    (hs : ∀ d R : ℝ, 1 ≤ d → d ≤ R → A⁻¹ * (d / R) ^ γ ≤
      Real.sqrt (axialCorrelation ν ⌊R⌋₊) / Real.sqrt (axialCorrelation ν ⌊d⌋₊)) :
    Nonempty (Calibration ν γ L) := by
  obtain ⟨B, hB, hpatch⟩ := Wiring.exists_patchScale_le_sqrt_axial ν
  have hL₀ := zero_lt_one.trans_le hL
  have hB₀ := zero_lt_one.trans_le hB
  let k := ⌈L⌉₊
  have hk : L ≤ (k : ℝ) := Nat.le_ceil L
  have hk₀ := hL₀.trans_le hk
  refine ⟨hL, A * B * L ^ γ, by positivity, ?_, (k : ℝ) ^ 2, by positivity, ?_⟩
  · intro R w r h
    have hr := h.pos
    have hr₀ : (0 : ℝ) < r := by positivity
    have hR := hr₀.trans_le h.below
    have hw := h.width
    have ha := hs r R (by exact_mod_cast hr) h.below
    rw [Nat.floor_natCast, inv_mul_le_iff₀ hA, ← mul_div_assoc,
      le_div_iff₀ (Wiring.sqrt_axial_pos ν r)] at ha
    have hpow : (w / L) ^ γ ≤ ((r : ℝ) / R) ^ γ := by
      apply Real.rpow_le_rpow (by positivity) _ hγ.le
      rw [div_le_div_iff₀ hL₀ hR, mul_comm (r : ℝ)]
      exact h.lower
    have hpatch' := hpatch r
    rw [Wiring.patchScale_of_pos ν hr] at hpatch'
    have hunit := Wiring.sqrt_axial_pos ν ⌊R⌋₊
    calc
      _ ≤ unit ν R * (B * Real.sqrt (axialCorrelation ν r)) :=
        mul_le_mul_of_nonneg_left hpatch' (unit_pos _ _).le
      _ = B * (Real.sqrt (axialCorrelation ν r) / Real.sqrt (axialCorrelation ν ⌊R⌋₊)) := by
        unfold unit; ring
      _ ≤ B * (A / (w / L) ^ γ) := by
        apply mul_le_mul_of_nonneg_left _ hB₀.le
        rw [div_le_div_iff₀ hunit (by positivity), mul_comm]
        exact (mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg _)).trans ha
      _ = _ := by rw [Real.div_rpow hw.le hL₀.le, Real.rpow_neg hw.le, div_div_eq_mul_div]; ring
  · intro r s hr hrs h
    apply IsingI.WireBound.root_density_le ν hr hrs
    exact_mod_cast h.trans (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _))

namespace Calibration

variable (q : Calibration ν γ L)

theorem step_le (q : Calibration ν γ L) (h : Fits L R w r) :
    R / (4 * r) ≤ L * w ^ (-1 : ℝ) := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr h.pos
  have hw := h.width
  have hL := q.large
  rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hw, mul_comm R]
  exact h.lower.trans (by nlinarith [mul_pos (zero_lt_one.trans_le hL) hr])

theorem transferred (hr : 0 < r) (hrs : r ≤ s) (hscale : (s : ℝ) ≤ L * r)
    (ht : Fits L R w t) :
    unit ν R * (Real.sqrt (density ν t / density ν s) * Real.sqrt (density ν r)) ≤
      q.M * q.K * w ^ (-γ) := by
  have hs := density_pos ν (hr.trans_le hrs)
  have hd := density_pos ν ht.pos
  rw [Real.sqrt_div hd.le]
  calc
    _ ≤ unit ν R * (Real.sqrt (density ν t) / Real.sqrt (density ν s) *
        (q.M * Real.sqrt (density ν s))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (q.compare hr hrs hscale)
        (by positivity)) (unit_pos _ _).le
    _ = q.M * (unit ν R * Real.sqrt (density ν t)) := by
      have hpos := Real.sqrt_pos.mpr hs
      field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left (q.arm ht) q.cmp_pos.le).trans_eq (by ring)

theorem arm_sq (h : Fits L R w r) :
    unit ν R ^ 2 * density ν r ≤ q.K ^ 2 * w ^ (-2 * γ) := by
  have hx := pow_le_pow_left₀ (mul_nonneg (unit_pos _ _).le
    (Real.sqrt_nonneg _)) (q.arm h) 2
  rw [mul_pow, Real.sq_sqrt (density_pos ν h.pos).le, mul_pow,
    ← Real.rpow_mul_natCast h.width.le] at hx
  exact hx.trans_eq (by rw [show -γ * (↑(2 : ℕ) : ℝ) = -2 * γ by norm_num; ring])

theorem transferred_sq (hr : 0 < r) (hrs : r ≤ s) (hscale : (s : ℝ) ≤ L * r)
    (ht : Fits L R w t) :
    unit ν R ^ 2 * (density ν t / density ν s * density ν r) ≤
      (q.M * q.K) ^ 2 * w ^ (-2 * γ) := by
  have hs := density_pos ν (hr.trans_le hrs)
  have hd := density_pos ν ht.pos
  have h := q.transferred hr hrs hscale ht
  have hx := pow_le_pow_left₀ (mul_nonneg (unit_pos _ _).le (by positivity)) h 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hd.le hs.le), Real.sq_sqrt
    (density_pos ν hr).le, mul_pow, ← Real.rpow_mul_natCast ht.width.le] at hx
  exact hx.trans_eq (by rw [show -γ * (↑(2 : ℕ) : ℝ) = -2 * γ by norm_num; ring])

end Calibration
end UniqueCFT.Lattice.Collision
end
