module

public import UniqueCFT.Lattice.Overlap.Dose
public import QFTModel.Ising3D.Definition
import NonGaussianQFT.Mirror.MMS

/-! A uniform real-coordinate bound for sampled lattice spins in axial
units. The displacement of the sampled sites may vanish, even when the
two distinct physical positions lie on opposite sides of the same cell. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open QFTInfra.Foundation QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (spinCorrelation axialCorrelation
  latticeRadius latticeRadius_cast)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState (selectionMMS)

variable {ν : CriticalState} {γ A : ℝ}

/-- The closest relevant scale is one lattice spacing. Both rounding
errors can be absorbed into the same displacement estimate. -/
theorem physical_gap {R : ℝ} (hR : 0 < R) {x y : Point 2} {u v : Site}
    (hx : ‖latticePoint R⁻¹ u - x‖ ≤ R⁻¹) (hy : ‖latticePoint R⁻¹ v - y‖ ≤ R⁻¹) :
    ‖y - x‖ ≤ 3 * (max 1 (latticeRadius (v - u) : ℝ) / R) := by
  have he : latticePoint R⁻¹ v - latticePoint R⁻¹ u = R⁻¹ • latticePoint 1 (v - u) := by
    ext i
    simp [latticePoint, mul_sub]
  have hn : ‖latticePoint R⁻¹ v - latticePoint R⁻¹ u‖ =
      R⁻¹ * (latticeRadius (v - u) : ℝ) := by
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), latticeRadius_cast]
    rfl
  have h := norm_sub_le_norm_sub_add_norm_sub y (latticePoint R⁻¹ v) x
  rw [norm_sub_rev y (latticePoint R⁻¹ v)] at h
  have h' := norm_sub_le_norm_sub_add_norm_sub (latticePoint R⁻¹ v) (latticePoint R⁻¹ u) x
  rw [hn] at h'
  rw [div_eq_inv_mul]
  let r : ℝ := latticeRadius (v - u)
  have h₁ := mul_le_mul_of_nonneg_left (le_max_left 1 r) (inv_pos.mpr hR).le
  have h₂ := mul_le_mul_of_nonneg_left (le_max_right 1 r) (inv_pos.mpr hR).le
  unfold r at h₁ h₂
  linarith only [hx, hy, h, h', h₁, h₂]

/-- The zero-displacement spin is bounded by a fixed multiple of the
axial value one spacing away. -/
theorem spin_le_truncated_axial (ν : CriticalState) :
    ∃ F : ℝ, 0 < F ∧ ∀ z : Site, spinCorrelation ν z ≤
      F * axialCorrelation ν ⌊max 1 (latticeRadius z : ℝ)⌋₊ := by
  let F := max 1 (axialCorrelation ν 0 / axialCorrelation ν 1)
  have hF : 1 ≤ F := le_max_left _ _
  refine ⟨F, zero_lt_one.trans_le hF, fun z => (selectionMMS ν).upper z |>.trans ?_⟩
  by_cases hz : latticeRadius z = 0
  · rw [hz, Nat.cast_zero, max_eq_left zero_le_one, Nat.floor_one]
    have hp := axial_pos ν 1
    rw [Nat.floor_one] at hp
    exact (div_le_iff₀ hp).mp (le_max_right _ _)
  · have hl : 1 ≤ (latticeRadius z : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    rw [max_eq_right hl, Nat.floor_natCast]
    have hp := axial_pos ν (latticeRadius z)
    rw [Nat.floor_natCast] at hp
    exact le_mul_of_one_le_left hp.le hF

/-- A lower sliding power on the field amplitude gives the matching
upper short-distance bound in spin units. -/
theorem axial_short_distance (hA : 0 < A)
    (h : ∀ s R : ℝ, 1 ≤ s → s ≤ R → A⁻¹ * (s / R) ^ γ ≤
      Real.sqrt (axialCorrelation ν ⌊R⌋₊) / Real.sqrt (axialCorrelation ν ⌊s⌋₊))
    {s R : ℝ} (hs : 1 ≤ s) (hr : s ≤ R) :
    axialCorrelation ν ⌊s⌋₊ / axialCorrelation ν ⌊R⌋₊ ≤ A ^ 2 * (s / R) ^ (-(2 * γ)) := by
  have hs' := zero_lt_one.trans_le hs
  have hR := hs'.trans_le hr
  have ht := h s R hs hr
  rw [inv_mul_le_iff₀ hA, ← mul_div_assoc,
    le_div_iff₀ (Real.sqrt_pos.mpr (axial_pos ν s))] at ht
  have hh := pow_le_pow_left₀ (by positivity) ht 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (axial_pos ν _).le, Real.sq_sqrt (axial_pos ν _).le,
    ← Real.rpow_mul_natCast (div_pos hs' hR).le, Nat.cast_ofNat, mul_comm γ] at hh
  rw [Real.rpow_neg (div_pos hs' hR).le, ← div_eq_mul_inv,
    div_le_div_iff₀ (axial_pos ν R) (Real.rpow_pos_of_pos (div_pos hs' hR) _), mul_comm]
  exact hh

/-- Bound a sampled covariance by one common integrable power profile
for all lattice resolutions and all admissible choices of representatives. -/
theorem sampled_envelope (hγ : 0 < γ) (hA : 0 < A)
    (h : ∀ s R : ℝ, 1 ≤ s → s ≤ R → A⁻¹ * (s / R) ^ γ ≤
      Real.sqrt (axialCorrelation ν ⌊R⌋₊) / Real.sqrt (axialCorrelation ν ⌊s⌋₊)) :
    ∃ D : ℝ, 0 < D ∧ ∀ R : ℝ, 1 ≤ R → ∀ x y : Point 2, x ≠ y →
      ∀ u v : Site, ‖latticePoint R⁻¹ u - x‖ ≤ R⁻¹ →
        ‖latticePoint R⁻¹ v - y‖ ≤ R⁻¹ →
        spinCorrelation ν (v - u) / axialCorrelation ν ⌊R⌋₊ ≤
          D * (1 + ‖y - x‖ ^ (-(2 * γ))) := by
  obtain ⟨F, hF, hf⟩ := spin_le_truncated_axial ν
  let B := A ^ 2 * (3 : ℝ) ^ (2 * γ)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨F * max 1 B, by positivity, ?_⟩
  intro R hR x y hxy u v hx hy
  have hR' := zero_lt_one.trans_le hR
  have ht := norm_sub_pos_iff.mpr hxy.symm
  let s := max 1 (latticeRadius (v - u) : ℝ)
  have hs : 1 ≤ s := le_max_left _ _
  have hd : ‖y - x‖ / 3 ≤ s / R :=
    (div_le_iff₀' (by norm_num : (0 : ℝ) < 3)).mpr (physical_gap hR' hx hy)
  have hp : 0 < ‖y - x‖ ^ (-(2 * γ)) := Real.rpow_pos_of_pos ht _
  apply (div_le_div_of_nonneg_right (hf (v - u)) (axial_pos ν R).le).trans
  rw [mul_div_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hF.le
  rcases le_total s R with hr | hr
  · have he : (s / R) ^ (-(2 * γ)) ≤ (3 : ℝ) ^ (2 * γ) * ‖y - x‖ ^ (-(2 * γ)) := by
      have hm := Real.rpow_le_rpow_of_nonpos (by positivity) hd
        (show -(2 * γ) ≤ 0 by linarith)
      apply hm.trans_eq
      rw [Real.div_rpow ht.le (by norm_num : (0 : ℝ) ≤ 3),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), div_inv_eq_mul, mul_comm]
    apply (axial_short_distance hA h hs hr).trans
    apply (mul_le_mul_of_nonneg_left he (sq_nonneg A)).trans
    rw [← mul_assoc]
    exact mul_le_mul (le_max_right _ _) (le_add_of_nonneg_left zero_le_one) hp.le
      (zero_le_one.trans (le_max_left _ _))
  · have hu := (div_le_one (axial_pos ν R)).mpr
      ((selectionMMS ν).antitone (Nat.floor_mono hr))
    exact hu.trans (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
      (le_add_of_nonneg_right hp.le))

end UniqueCFT.Overlap
end
