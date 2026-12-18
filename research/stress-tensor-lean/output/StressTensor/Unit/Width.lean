module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The closest positive odd cell width and the exact losses incurred
when its localization radius is enlarged by a power of the scale ratio.
The mesh parameter R ranges over the reals throughout. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit

open Filter
open scoped Topology

/-- At the tie between adjacent odd integers the larger one is used. -/
def oddWidth (t : ℝ) : ℕ := 2 * ⌊t / 2⌋₊ + 1

theorem oddWidth_odd (t : ℝ) : Odd (oddWidth t) := ⟨_, rfl⟩

theorem oddWidth_distance {t : ℝ} (ht : 0 ≤ t) : |(oddWidth t : ℝ) - t| ≤ 1 := by
  unfold oddWidth
  push_cast
  have h₁ := Nat.floor_le (div_nonneg ht (by norm_num : (0 : ℝ) ≤ 2))
  have h₂ := Nat.lt_floor_add_one (t / 2)
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

/-- The actual rounded cell width of unit (3). -/
def width (l R : ℝ) : ℝ := oddWidth (R ^ (1 - l))

variable {R s r l ω δ τ D K ρ : ℝ}

theorem width_pos (l R : ℝ) : 0 < width l R := by
  unfold width oddWidth
  positivity

theorem width_upper (hl : l ≤ 1) (hR : 1 ≤ R) : width l R ≤ 2 * R ^ (1 - l) := by
  have ht := Real.one_le_rpow hR (sub_nonneg.mpr hl)
  have hu := (abs_le.mp (oddWidth_distance (zero_le_one.trans ht))).2
  unfold width
  linarith only [ht, hu]

theorem width_tendsto (hl : l < 1) : Tendsto (width l) atTop atTop := by
  have ht := tendsto_rpow_atTop (sub_pos.mpr hl)
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [ht.eventually (eventually_ge_atTop (n + 1)), eventually_gt_atTop 0]
    with R hR hp
  have hu := (abs_le.mp (oddWidth_distance (Real.rpow_nonneg hp.le (1 - l)))).1
  unfold width
  linarith only [hR, hu]

/-- Splitting off the cell dimension before paying the cutoff loss. -/
theorem cutoff_ratio (hR : 0 < R) (hs : 0 < s) (ω : ℝ) :
    s * (R / s) ^ ω / R = (s / R) ^ (1 - ω) := by
  rw [Real.rpow_sub (div_pos hs hR), Real.rpow_one,
    show R / s = (s / R)⁻¹ from (inv_div _ _).symm,
    Real.inv_rpow (div_nonneg hs.le hR.le), div_eq_mul_inv (s / R) ((s / R) ^ ω),
    div_mul_eq_mul_div]

theorem width_ratio (hR : 0 < R) (hs : s ≤ D * R ^ (1 - l)) :
    s / R ≤ D * R ^ (-l) := by
  rw [div_le_iff₀ hR, mul_assoc, ← Real.rpow_add_one hR.ne', add_comm, ← sub_eq_add_neg]
  exact hs

/-- A support radius bounded by a constant times s (R/s)^ω is sublinear
when s ≤ D R^(1-l), l positive and ω strictly less than one. -/
theorem cutoff_sublinear {r s : ℝ → ℝ}
    (hl : 0 < l) (hω : ω < 1) (hK : 0 < K)
    (hs : ∀ᶠ R in atTop, 0 < s R ∧ s R ≤ D * R ^ (1 - l))
    (hr : ∀ᶠ R in atTop, r R ≤ K * s R * (R / s R) ^ ω)
    (hρ : 0 < ρ) : ∀ᶠ R in atTop, r R ≤ ρ * R := by
  have hlim : Tendsto (fun R : ℝ => K * (D * R ^ (-l)) ^ (1 - ω)) atTop (𝓝 0) := by
    have ht := (((tendsto_rpow_neg_atTop hl).const_mul D).rpow_const
      (Or.inr (sub_pos.mpr hω).le)).const_mul K
    simpa only [mul_zero, Real.zero_rpow (sub_pos.mpr hω).ne'] using ht
  filter_upwards [hs, hr, eventually_gt_atTop 0, hlim.eventually_le_const hρ] with R hS h hR he
  rw [← div_le_iff₀ hR]
  refine (div_le_div_of_nonneg_right h hR.le).trans (le_trans ?_ he)
  rw [mul_assoc, mul_div_assoc, cutoff_ratio hR hS.1]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (div_nonneg hS.1.le hR.le) (width_ratio hR hS.2)
      (sub_nonneg.mpr hω.le)) hK.le

/-- Unit (2) at an enlarged power-width support, with the s⁻³ cell
normalization. The loss δ − ω(3+δ) must remain positive. -/
theorem cutoff_power (hR : 1 ≤ R) (hs : 0 < s)
    (hs' : s ≤ D * R ^ (1 - l)) (hD : 0 < D) (hK : 0 < K)
    (hr : 0 ≤ r) (hr' : r ≤ K * s * (R / s) ^ ω)
    (hρ : 0 < ρ) (hδ : 0 < δ) (he : 0 ≤ δ - ω * (3 + δ))
    (hτ : τ ≤ l * (δ - ω * (3 + δ))) :
    (r / (ρ * R)) ^ (3 + δ) * s ^ (-3 : ℝ) ≤
      ((K / ρ) ^ (3 + δ) * D ^ (δ - ω * (3 + δ))) * R ^ (-3 - τ) := by
  let η := δ - ω * (3 + δ)
  have hp := zero_lt_one.trans_le hR
  have hq := div_pos hs hp
  have ht : r / (ρ * R) ≤ K / ρ * (s / R) ^ (1 - ω) := by
    refine (div_le_div_of_nonneg_right hr' (mul_pos hρ hp).le).trans_eq ?_
    rw [← cutoff_ratio hp hs, div_mul_div_comm, ← mul_assoc]
  have hd : (s / R) ^ ((1 - ω) * (3 + δ)) * s ^ (-3 : ℝ) =
      (s / R) ^ η * R ^ (-3 : ℝ) := by
    rw [show (1 - ω) * (3 + δ) = η + 3 by unfold η; ring, Real.rpow_add hq,
      Real.div_rpow hs.le hp.le 3, Real.rpow_neg hs.le, Real.rpow_neg hp.le]
    have hsn := (Real.rpow_pos_of_pos hs 3).ne'
    field_simp
  calc
    _ ≤ (K / ρ * (s / R) ^ (1 - ω)) ^ (3 + δ) * s ^ (-3 : ℝ) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) ht (by positivity))
        (by positivity)
    _ = (K / ρ) ^ (3 + δ) * ((s / R) ^ η * R ^ (-3 : ℝ)) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hq.le, mul_assoc, hd]
    _ ≤ (K / ρ) ^ (3 + δ) * ((D * R ^ (-l)) ^ η * R ^ (-3 : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hq.le (width_ratio hp hs') he) (by positivity)) (by positivity)
    _ = ((K / ρ) ^ (3 + δ) * D ^ η) * R ^ (-3 - l * η) := by
      rw [Real.mul_rpow hD.le (by positivity), ← Real.rpow_mul hp.le, mul_assoc (D ^ η),
        ← Real.rpow_add hp, show -l * η + -3 = -3 - l * η by ring, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hR (sub_le_sub_left hτ _)) (by positivity)

end StressTensor.Unit
end
