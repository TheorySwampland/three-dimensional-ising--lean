module

public import StressTensor.Bump.Seed
import UniqueCFT.Conformal.Radial.Strong
import UniqueCFT.Analysis.HarmonicProfile
import Mathlib.Tactic.Ring

/-! A fixed radial mollifier at every positive scale. The half-radius
reserve keeps even the closed support inside the open Euclidean ball. -/

@[expose] public section
noncomputable section
namespace StressTensor.Bump

open MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open Orbit (bump bump_apply)

/-- A common inner profile leaves room for the exterior measurements. -/
def seed : Orbit.Seed :=
  let p := Classical.choice Orbit.seed_exists
  let ht : (0 : ℝ) < 1 / 8 := by norm_num
  let h := unit_of_seed p ht 0
  { test := bump p (1 / 8) ht 0
    compact := h.hasCompactSupport
    nonneg := h.nonneg
    mass := h.mass
    support := fun x hx => by
      have hb := Metric.mem_closedBall.mp (h.support hx)
      rw [dist_zero_right] at hb
      exact hb.trans (by norm_num)
    radial := fun hxy => radial_of_seed p ht (by simpa only [sub_zero] using hxy) }

theorem seed_inner {x : Point 2} (hx : seed.test x ≠ 0) : radius x ≤ 1 / 8 := by
  have h : radius (x - 0) ≤ (1 : ℝ) / 8 :=
    support_radius (Classical.choice Orbit.seed_exists) (by norm_num : (0 : ℝ) < 1 / 8) 0
      (show x ∈ Function.support ⇑(bump (Classical.choice Orbit.seed_exists) (1 / 8)
        (by norm_num) 0) from hx)
  rwa [sub_zero] at h

/-- The report centered at x is zero at nonpositive scales. -/
def centered (r : ℝ) (x : Point 2) : RealTest :=
  if hr : 0 < r then bump seed (r / 2) (half_pos hr) x else 0

/-- The zero-centered convolution kernel. -/
def φ (r : ℝ) : RealTest := centered r 0

variable {r s : ℝ}

theorem centered_eq (hr : 0 < r) (x : Point 2) :
    centered r x = bump seed (r / 2) (half_pos hr) x :=
  dite_eq_left hr

theorem centered_apply (r : ℝ) (x y : Point 2) : centered r x y = φ r (y - x) := by
  by_cases hr : 0 < r
  · rw [φ, centered_eq hr, centered_eq hr, bump_apply, bump_apply, sub_zero]
  · rw [φ, centered, centered, dite_eq_right hr, dite_eq_right hr]
    rfl

theorem apply_of_pos (hr : 0 < r) (x : Point 2) :
    φ r x = (r / 2)⁻¹ ^ 3 * seed.test ((r / 2)⁻¹ • x) := by
  rw [φ, centered_eq hr, bump_apply, sub_zero]

theorem centered_unit_half (hr : 0 < r) (x : Point 2) :
    IsUnitBumpAt (centered r x) x (r / 2) := by
  rw [centered_eq hr]
  exact unit_of_seed seed (half_pos hr) x

theorem centered_unit (hr : 0 < r) (x : Point 2) : IsUnitBumpAt (centered r x) x r :=
  (centered_unit_half hr x).mono (half_le_self hr.le)

theorem unit_half (hr : 0 < r) : IsUnitBumpAt (φ r) 0 (r / 2) := centered_unit_half hr 0

theorem unit (hr : 0 < r) : IsUnitBumpAt (φ r) 0 r := centered_unit hr 0

theorem nonneg (r : ℝ) (x : Point 2) : 0 ≤ φ r x := by
  by_cases hr : 0 < r
  · exact (unit hr).nonneg x
  · rw [φ, centered, dite_eq_right hr]
    exact le_rfl

theorem mass (hr : 0 < r) : (∫ x, φ r x) = 1 := (unit hr).mass

theorem compact (r : ℝ) : HasCompactSupport ⇑(φ r) := by
  by_cases hr : 0 < r
  · exact (unit hr).hasCompactSupport
  · rw [φ, centered, dite_eq_right hr]
    exact HasCompactSupport.zero

open scoped ContDiff in
theorem smooth (r : ℝ) : ContDiff ℝ ∞ ⇑(φ r) := (φ r).smooth _

theorem centered_tsupport (hr : 0 < r) (x : Point 2) :
    tsupport ⇑(centered r x) ⊆ {y | radius (y - x) ≤ r / 2} := by
  rw [centered_eq hr]
  exact tsupport_radius seed (half_pos hr) x

theorem tsupport_half (hr : 0 < r) : tsupport ⇑(φ r) ⊆ {x | radius x ≤ r / 2} := by
  simpa only [φ, sub_zero] using centered_tsupport hr 0

theorem centered_compact (hr : 0 < r) (x : Point 2) : HasCompactSupport ⇑(centered r x) :=
  (centered_unit hr x).hasCompactSupport

theorem tsupport_subset (hr : 0 < r) : tsupport ⇑(φ r) ⊆ {x | radius x < r} :=
  fun _ hx => lt_of_le_of_lt (tsupport_half hr hx) (half_lt_self hr)

theorem tsupport_sixteenth (hr : 0 < r) :
    tsupport ⇑(φ r) ⊆ {p | radius p ≤ r / 16} := by
  have hc : Continuous radius := by unfold radius; fun_prop
  refine closure_minimal ?_ (isClosed_le hc continuous_const)
  intro p hp
  have h := seed_inner (x := (r / 2)⁻¹ • p) (fun he =>
    hp (by rw [apply_of_pos hr, he, mul_zero]))
  rw [UniqueCFT.Radial.radius_scale (inv_pos.mpr (half_pos hr)),
    inv_mul_le_iff₀ (half_pos hr)] at h
  exact h.trans_eq (by ring)

theorem phi_radius : ∀ p ∈ tsupport (φ 1 : Point 2 → ℝ), radius p ≤ 1 / 16 :=
  fun _ hp => tsupport_sixteenth zero_lt_one hp

theorem phi_inner : ∀ p ∈ tsupport (φ 1 : Point 2 → ℝ), ‖p‖ < 1 / 8 :=
  fun p hp => (UniqueCFT.norm_le_euclidean_radius p).trans_lt
    ((phi_radius p hp).trans_lt (by norm_num))

theorem radial (r : ℝ) {x y : Point 2} (h : radius x = radius y) : φ r x = φ r y := by
  by_cases hr : 0 < r
  · rw [φ, centered_eq hr]
    exact radial_of_seed seed (half_pos hr) (by simpa only [sub_zero] using h)
  · rw [φ, centered, dite_eq_right hr]
    rfl

theorem rotate (r : ℝ) {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.transpose * Q = 1)
    (x : Point 2) : φ r (Q.mulVec x) = φ r x :=
  radial r (TwoPoint.radius_mulVec hQ x)

theorem householder (r : ℝ) (y x : Point 2) :
    φ r ((UniqueCFT.Radial.householder y).mulVec x) = φ r x :=
  rotate r (UniqueCFT.Radial.householder_orthogonal y) x

theorem even (r : ℝ) (x : Point 2) : φ r (-x) = φ r x := by
  apply radial
  simp [radius]

theorem scale_mul (hs : 0 < s) (hr : 0 < r) (x : Point 2) :
    φ (s * r) x = s⁻¹ ^ 3 * φ r (s⁻¹ • x) := by
  rw [apply_of_pos (mul_pos hs hr), apply_of_pos hr, mul_div_assoc, mul_inv_rev, mul_pow,
    mul_smul]
  ring

theorem scale (hr : 0 < r) (x : Point 2) :
    φ r x = r⁻¹ ^ 3 * φ 1 (r⁻¹ • x) := by
  simpa only [mul_one] using scale_mul hr zero_lt_one x

end StressTensor.Bump
end
