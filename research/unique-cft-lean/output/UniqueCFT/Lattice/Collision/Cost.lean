module

public import UniqueCFT.Lattice.Collision.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized one-, two-, and three-point costs

The physical centered difference takes a step of two lattice spacings
on the even sublattice. Its denominator is therefore `4 / R`.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Lattice.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.BoxHit

/-- Conversion from a spin difference to the physical difference quotient. -/
def slope (ν : CriticalState) (R : ℝ) : ℝ := R / 4 * unit ν R

theorem slope_pos (ν : CriticalState) {R : ℝ} (h : 0 < R) : 0 < slope ν R :=
  mul_pos (by positivity) (unit_pos _ _)

namespace Transfer

variable {ν : CriticalState} {γ L R d w u : ℝ} {a t r s U T : ℕ}
    (h : Transfer ν) (q : Calibration ν γ L)

/-- Constants for the local estimates, before folding the finite list
into a single constant for all branches. -/
def singleConstant : ℝ := L * h.A * q.K

def referenceConstant : ℝ := L * h.A ^ 2 * q.K ^ 2

def pairConstant : ℝ := L * h.C * h.A ^ 2 * (q.M * q.K) ^ 2

def centeredConstant : ℝ := h.pairConstant q * h.C * h.A * (q.M * q.K)

def rawConstant : ℝ := L * h.C * h.A ^ 3 * (q.M * q.K) * q.K ^ 2

def costConstant : ℝ :=
  max (max (h.singleConstant q) (h.referenceConstant q))
    (max (h.pairConstant q) (max (h.centeredConstant q) (h.rawConstant q)))

theorem costConstant_pos : 0 < h.costConstant q := by
  have hl := zero_lt_one.trans_le q.large
  have ha := h.arm_pos
  have hk := q.pos
  exact lt_of_lt_of_le (show 0 < h.singleConstant q by unfold singleConstant; positivity)
    ((le_max_left _ _).trans (le_max_left _ _))

theorem normalized_step (ht : Fits L R w t) :
    slope ν R * (h.A * Real.sqrt (density ν t) / t) ≤ h.singleConstant q * w ^ (-1 - γ) := by
  have hR := (Nat.cast_pos.mpr ht.pos : (0 : ℝ) < t).trans_le ht.below
  have hA := h.arm_pos
  have hw := ht.width
  have hL := zero_lt_one.trans_le q.large
  have hn := unit_pos ν R
  calc
    _ = h.A * (R / (4 * t) * (unit ν R * Real.sqrt (density ν t))) := by
      unfold slope
      ring
    _ ≤ h.A * (L * w ^ (-1 : ℝ) * (q.K * w ^ (-γ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (q.step_le ht) (q.arm ht)
        (by positivity) (by positivity)) hA.le
    _ = _ := by
      rw [singleConstant, sub_eq_add_neg, Real.rpow_add hw]
      ring

theorem normalized_reference (ht : Fits L R d t) :
    slope ν R * unit ν R * h.pairCost t ≤
      h.referenceConstant q * (d ^ (-1 : ℝ) * d ^ (-2 * γ)) := by
  have hA := h.arm_pos
  have hd := ht.width
  have hx := density_pos ν ht.pos
  have hL := zero_lt_one.trans_le q.large
  calc
    _ = h.A ^ 2 * (R / (4 * t) * (unit ν R ^ 2 * density ν t)) := by
      unfold slope pairCost
      ring
    _ ≤ h.A ^ 2 * (L * d ^ (-1 : ℝ) * (q.K ^ 2 * d ^ (-2 * γ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (q.step_le ht) (q.arm_sq ht)
        (by positivity) (by positivity)) (sq_nonneg _)
    _ = _ := by unfold referenceConstant; ring

theorem normalized_pair (ht : Fits L R d t) (hs : Fits L R w s)
    (htr : t ≤ r) (hscale : (r : ℝ) ≤ L * t) :
    slope ν R * unit ν R * (h.C * (density ν s / density ν r) * h.pairCost t) ≤
      h.pairConstant q * (d ^ (-1 : ℝ) * w ^ (-2 * γ)) := by
  have hA := h.arm_pos
  have hC := h.positive
  have hd := ht.width
  have h₁ := density_pos ν ht.pos
  have h₂ := density_pos ν hs.pos
  have h₃ := density_pos ν (ht.pos.trans_le htr)
  have hL := zero_lt_one.trans_le q.large
  calc
    _ = h.C * h.A ^ 2 * (R / (4 * t) *
        (unit ν R ^ 2 * (density ν s / density ν r * density ν t))) := by
      unfold slope pairCost
      ring
    _ ≤ h.C * h.A ^ 2 * (L * d ^ (-1 : ℝ) * ((q.M * q.K) ^ 2 * w ^ (-2 * γ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (q.step_le ht)
        (q.transferred_sq ht.pos htr hscale hs) (by positivity) (by positivity)) (by positivity)
    _ = _ := by unfold pairConstant; ring

theorem normalized_centered (ht : Fits L R d t) (hs : Fits L R w s)
    (hT : Fits L R u T) (htr : t ≤ r) (hscale : (r : ℝ) ≤ L * t)
    (hsU : s ≤ U) (hscale' : (U : ℝ) ≤ L * s) :
    slope ν R * unit ν R ^ 2 *
        (h.C * Real.sqrt (density ν T / density ν U) *
          (h.C * (density ν s / density ν r) * h.pairCost t * (h.A * Real.sqrt (density ν s)))) ≤
      h.centeredConstant q * (d ^ (-1 : ℝ) * w ^ (-2 * γ) * u ^ (-γ)) := by
  have hA := h.arm_pos
  have hC := h.positive
  have hd := ht.width
  have hw := hs.width
  have hL := zero_lt_one.trans_le q.large
  have hn := unit_pos ν R
  calc
    _ = h.C * h.A * ((slope ν R * unit ν R *
        (h.C * (density ν s / density ν r) * h.pairCost t)) *
        (unit ν R * (Real.sqrt (density ν T / density ν U) * Real.sqrt (density ν s)))) := by ring
    _ ≤ h.C * h.A * ((h.pairConstant q * (d ^ (-1 : ℝ) * w ^ (-2 * γ))) *
        (q.M * q.K * u ^ (-γ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (h.normalized_pair q ht hs htr hscale)
        (q.transferred hs.pos hsU hscale' hT) (by positivity)
        (by unfold pairConstant; positivity)) (by positivity)
    _ = _ := by unfold centeredConstant; ring

theorem normalized_raw (ht : Fits L R d t) (hs : Fits L R w s)
    (hT : Fits L R u T) (htU : t ≤ U) (hscale : (U : ℝ) ≤ L * t) :
    slope ν R * unit ν R ^ 2 *
        (h.C * Real.sqrt (density ν T / density ν U) *
          (h.A * Real.sqrt (density ν t) / (t : ℝ) *
            (h.A * Real.sqrt (density ν s)) * (h.A * Real.sqrt (density ν s)))) ≤
      h.rawConstant q * (d ^ (-1 : ℝ) * w ^ (-2 * γ) * u ^ (-γ)) := by
  have hA := h.arm_pos
  have hC := h.positive
  have hd := ht.width
  have hu := hT.width
  have hx := density_pos ν hs.pos
  have hL := zero_lt_one.trans_le q.large
  have hn := unit_pos ν R
  have hk := q.pos
  have hm := q.cmp_pos
  calc
    _ = h.C * h.A ^ 3 * (R / (4 * t) *
        (unit ν R * (Real.sqrt (density ν T / density ν U) * Real.sqrt (density ν t))) *
        (unit ν R ^ 2 * density ν s)) := by
      unfold slope
      rw [← Real.sq_sqrt hx.le]
      rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
      ring
    _ ≤ h.C * h.A ^ 3 * (L * d ^ (-1 : ℝ) * (q.M * q.K * u ^ (-γ)) *
        (q.K ^ 2 * w ^ (-2 * γ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul (q.step_le ht)
        (q.transferred ht.pos htU hscale hT) (by positivity) (by positivity))
        (q.arm_sq hs) (by positivity) (by positivity)) (by positivity)
    _ = _ := by unfold rawConstant; ring

end Transfer
end UniqueCFT.Lattice.Collision
end
