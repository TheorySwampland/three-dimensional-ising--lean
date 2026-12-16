module

public import IsingI.Wall.Pressure
public import IsingI.Magnetic.Scale
public import IsingI.Wired.Layer

/-! Choose one transverse width fraction for all high layers. Sliding
infrared control makes the separator response small compared with the
square root of the within-patch correlation. -/

@[expose] public section
noncomputable section
namespace IsingI.Wall

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS

/-- Magnetization threshold for a specified radius. -/
def level (ν : CriticalState) (R : ℕ) : ℝ := Real.sqrt (axialCorrelation ν R)

/-- Field strength attenuated by the unbounded bubble ratio. -/
def strength (ν : CriticalState) (c : ℝ) (R : ℕ) : ℝ :=
  c * Magnetic.baseField ν R / Magnetic.loss ν R

theorem level_pos (ν : CriticalState) (R : ℕ) : 0 < level ν R :=
  Real.sqrt_pos.mpr (ν.hasEnergyBound.axial_pos ν.selectionMMS R)

theorem strength_pos (ν : CriticalState) {c : ℝ} (hc : 0 < c) {R : ℕ} (hR : 0 < R) :
    0 < strength ν c R :=
  div_pos (mul_pos hc (Magnetic.baseField_pos ν hR)) (Magnetic.loss_pos ν hR)

/-- A fixed integer L works at every scale r ≥ L. A square of side
⌊r/L⌋ sees a correlation large compared with the square of the level at r. -/
theorem exists_width_fraction (ν : CriticalState) :
    ∃ L : ℕ, 0 < L ∧ ∀ r : ℕ, L ≤ r →
      ∃ t : ℕ, 0 < t ∧ 2*r ≤ 4*L*t ∧
        4 * level ν r < Real.sqrt (axialCorrelation ν (3*t) / 2) * Real.log (3/2) := by
  obtain ⟨E, hE, hslide⟩ := ν.axial_sliding
  have hlog : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  obtain ⟨L, hL⟩ := exists_nat_gt (max 3 (96 * E / Real.log (3/2)^2))
  have hL₃ : 3 < L := by exact_mod_cast (max_lt_iff.mp hL).1
  have hsize := (div_lt_iff₀ (sq_pos_of_pos hlog)).mp (max_lt_iff.mp hL).2
  refine ⟨L, by omega, ?_⟩
  intro r hr
  let t := r / L
  have ht : 0 < t := Nat.div_pos hr (by omega)
  have hlo : L*t ≤ r := Nat.mul_div_le r L
  have hup : r < L*(t+1) := Nat.lt_mul_div_succ r (by omega : 0 < L)
  have h3t : 3*t ≤ r := (Nat.mul_le_mul_right t hL₃.le).trans hlo
  refine ⟨t, ht, ?_, ?_⟩
  · have hLt := Nat.mul_le_mul_left L (show 1 ≤ t from ht)
    rw [Nat.mul_add, Nat.mul_one] at hup
    rw [Nat.mul_assoc 4]
    omega
  have hq := ν.hasEnergyBound.axial_pos ν.selectionMMS (3*t)
  have hp := ν.hasEnergyBound.axial_pos ν.selectionMMS r
  have hslide' := hslide (3*t) (by omega) r h3t
  have hm : (L : ℝ) * (t : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlo
  have hratio : (L : ℝ) * axialCorrelation ν r ≤ 3 * E * axialCorrelation ν (3*t) := by
    apply (mul_le_mul_iff_right₀ (show 0 < (t : ℝ) by positivity)).mp
    push_cast at hslide'
    linarith only [hslide', mul_le_mul_of_nonneg_right hm hp.le]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow, mul_pow, level, Real.sq_sqrt hp.le, Real.sq_sqrt (by positivity)]
  apply (mul_lt_mul_iff_right₀ (show 0 < (L : ℝ) by positivity)).mp
  linarith only [hratio, mul_lt_mul_of_pos_right hsize hq]

/-- The pressure cost of k layers controls k in units of the wired cost
at this radius. The extra bubble ratio cancels exactly. -/
theorem exists_cost_comparison (ν : CriticalState) {c B : ℝ} (hc : 0 < c) (hB : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, 0 < R → ∀ k : ℕ,
      (k : ℝ) * (strength ν c R * level ν R / 2) * (R : ℝ)^2 ≤ B →
      (k : ℝ) ≤ K * wiredCost ν R := by
  obtain ⟨E, hE, hχ⟩ := ν.hasEnergyBound.exists_susceptibility_le_axial ν.selectionMMS
  refine ⟨2 * B * Real.sqrt E / c, by positivity, ?_⟩
  intro R hR k hk
  have hq := ν.hasEnergyBound.axial_pos ν.selectionMMS R
  have hχ₀ := ν.boxSusceptibility_pos R
  have hloss := Magnetic.loss_pos ν hR
  have hr : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hb : Real.sqrt ((R : ℝ)^3 * boxSusceptibility ν R) ≤
      Real.sqrt E * (R : ℝ)^3 * level ν R := by
    have hA := level_pos ν R
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow, Real.sq_sqrt hE.le, level,
      Real.sq_sqrt hq.le]
    linarith only [mul_le_mul_of_nonneg_left (hχ R hR) (show 0 ≤ (R : ℝ)^3 by positivity)]
  let P := strength ν c R * level ν R / 2
  have hP : 0 < P := div_pos (mul_pos (strength_pos ν hc hR) (level_pos ν R)) (by norm_num)
  apply (mul_le_mul_iff_left₀ (mul_pos hP (sq_pos_of_pos hr))).mp
  rw [← mul_assoc (k : ℝ)]
  refine hk.trans ?_
  change B ≤ 2 * B * Real.sqrt E / c * ((R : ℝ) * Magnetic.loss ν R) * (P * (R : ℝ)^2)
  unfold P strength Magnetic.baseField
  field_simp
  linarith only [hb]

end IsingI.Wall
end
