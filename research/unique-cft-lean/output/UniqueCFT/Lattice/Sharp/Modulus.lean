module

public import UniqueCFT.Lattice.Sharp.Rows

/-!
# A uniform row modulus in susceptibility units

The diagonal cutoff is chosen first from the strictly growing bubble.
It then stays at a fixed fraction of the observation scale while the
diameter of the projection cells decreases.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sharp

open Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.Record (bubble)
open TwoPoint

variable (ν : CriticalState)

/-- A sufficiently thin diagonal region has small square mass. -/
theorem bubble_cutoff {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ R : ℝ, 1 ≤ a * R →
      2 * bubble ν (9 * ⌊a * R⌋₊) ≤ ε * R^3 * axialCorrelation ν ⌊R⌋₊ ^ 2 := by
  obtain ⟨δ, L, hδ, _, hL, hb⟩ := bubble_lower_power ν
  obtain ⟨_, B, _, hB, hc⟩ := bubble_axial_real ν
  obtain ⟨T, hT, he⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop (2 * L * B / ε)))).exists
  have ht : 0 < T := zero_lt_one.trans_le hT
  let a := 1 / (9 * T)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a, ha, by unfold a; exact div_le_self zero_le_one (by linarith), ?_⟩
  intro R hr
  have hR : 0 < R := pos_of_mul_pos_right (zero_lt_one.trans_le hr) ha.le
  have hR₀ : 1 ≤ R / T := by
    have h : R / T = 9 * (a * R) := by unfold a; field_simp
    linarith only [h, hr]
  have hrt : R / T ≤ R := div_le_self hR.le hT
  have hm : 9 * ⌊a * R⌋₊ ≤ ⌊R / T⌋₊ := by
    apply Nat.le_floor
    push_cast
    rw [show R / T = 9 * (a * R) by unfold a; field_simp]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg ha.le hR.le)) (by norm_num)
  have h := hb _ _ hR₀ hrt
  rw [show R / (R / T) = T by field_simp] at h
  have hk : 2 * L * B ≤ T ^ δ * ε := (div_le_iff₀ hε).mp he
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos ht δ)
  calc
    _ ≤ 2 * (T ^ δ * bubble ν ⌊R / T⌋₊) := by
      rw [mul_left_comm]
      gcongr
      exact bubble_mono ν hm
    _ ≤ 2 * (L * (B * R ^ 3 * axialCorrelation ν ⌊R⌋₊ ^ 2)) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
        (hc R (hR₀.trans hrt)).2 (zero_le_one.trans hL.le))) (by norm_num)
    _ = 2 * L * B * (R ^ 3 * axialCorrelation ν ⌊R⌋₊ ^ 2) := by ring
    _ ≤ T ^ δ * ε * (R ^ 3 * axialCorrelation ν ⌊R⌋₊ ^ 2) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := by ring

/-- Axial comparison at the fixed fraction chosen above. -/
theorem axial_fraction {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ R : ℝ, 1 ≤ a * R →
      axialCorrelation ν ⌊a * R⌋₊ ≤ B * axialCorrelation ν ⌊R⌋₊ := by
  obtain ⟨p, C, _, _, hC, h⟩ := axial_lower_power ν
  refine ⟨C / a ^ p, by positivity, fun R hr => ?_⟩
  have hR : 0 < R := pos_of_mul_pos_right (zero_lt_one.trans_le hr) ha.le
  have hh := h _ R hr (mul_le_of_le_one_left hR.le ha')
  rw [mul_div_cancel_right₀ _ hR.ne'] at hh
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact hh

/-- Constants are uniform in the domain and in the choice of distinct
observed sites. Bounded volume alone suffices. -/
theorem exists_row_modulus {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    ∃ d R₀ : ℝ, 0 < d ∧ 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∀ {ι : Type*} [Fintype ι] (x : ι → Site), Function.Injective x →
        (Fintype.card ι : ℝ) ≤ D * R^3 → ∀ i k,
        (latticeRadius (x i - x k) : ℝ) ≤ d * R →
        (∑ j, (spinCorrelation ν (x j - x i) - spinCorrelation ν (x j - x k))^2) ≤
          ε * R^3 * axialCorrelation ν ⌊R⌋₊ ^ 2 := by
  obtain ⟨a, ha, ha', hu⟩ := bubble_cutoff ν (half_pos hε)
  obtain ⟨B, hB, hb⟩ := axial_fraction ν ha ha'
  let d := min a (ε * a / (48 * D * B^2))
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d, max 1 (1 / a), hd, le_max_left _ _, ?_⟩
  intro R hR ι _ x hx hcard i k hik
  obtain ⟨hR', hr⟩ := max_le_iff.mp hR
  have hr₀ := zero_lt_one.trans_le hR'
  rw [div_le_iff₀' ha] at hr
  let m := ⌊a * R⌋₊
  have hm : 0 < m := (floor_radius hr).1
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdx : latticeRadius (x i - x k) ≤ m :=
    Nat.le_floor (hik.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr₀.le))
  refine (row_split ν x hx hm hdx le_rfl).trans ?_
  have hrow : 12 * (latticeRadius (x i - x k) : ℝ) * axialCorrelation ν m ^ 2 / m ≤
      ε / (2 * D) * axialCorrelation ν ⌊R⌋₊ ^ 2 := by
    have hstep : (latticeRadius (x i - x k) : ℝ) ≤ 2 * d / a * m := by
      refine hik.trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      linarith only [mul_le_mul_of_nonneg_left (floor_radius hr).2.1 hd.le]
    have hco : 24 * d * B^2 / a ≤ ε / (2 * D) := by
      rw [div_le_div_iff₀ ha (by positivity)]
      linarith only [(le_div_iff₀ (by positivity : 0 < 48 * D * B^2)).mp
        (show d ≤ ε * a / (48 * D * B^2) from min_le_right _ _)]
    have hq : 0 ≤ axialCorrelation ν m := ν.spinCorrelation_nonneg _
    calc
      _ ≤ 12 * (2 * d / a * m) * (B * axialCorrelation ν ⌊R⌋₊)^2 / m := by
        gcongr
        exact hb R hr
      _ = 24 * d * B^2 / a * axialCorrelation ν ⌊R⌋₊ ^ 2 := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hco (sq_nonneg _)
  have hfar := mul_le_mul hcard hrow
    (by positivity : 0 ≤ 12 * (latticeRadius (x i - x k) : ℝ) * axialCorrelation ν m ^ 2 / m)
    (by positivity)
  exact (add_le_add (hu R hr) hfar).trans_eq (by field_simp; ring)

end UniqueCFT.Sharp

end
