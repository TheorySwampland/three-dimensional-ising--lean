module

public import StressTensor.Unit.Width
public import StressTensor.Mirror.Ratio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The fixed-ratio shear projection, applied at the power-width cell.
The coefficient is chosen before the exterior radius. The error is uniform
even when the cell width corresponds to any S between R and 2R. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit

open Filter
open scoped Topology

/-- Geometric exponents for the cell width, enlargement, mirror gap
and final error, respectively. -/
structure Regime (l ω δ τ : ℝ) : Prop where
  width_pos : 0 < l
  width_lt_one : l < 1
  cutoff_pos : 0 < ω
  cutoff_lt_one : ω < 1
  gap : 0 < δ
  margin : 0 < δ - ω * (3 + δ)
  power : 0 < τ
  power_lt : τ < l * (δ - ω * (3 + δ))

/-- Simultaneous strict margins for the cell comparison in (4) and
the mirror projection in (5). -/
theorem exists_regime {δ κ η : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) (hη : 0 < η) :
    ∃ l ω τ : ℝ, Regime l ω δ τ ∧ ω < δ / (2 * (3 + δ)) ∧
      τ < l * η ∧ τ < (1 - l) * κ - 4 * l := by
  let l := κ / (2 * (4 + κ))
  let ω := δ / (4 * (3 + δ))
  have hl : 0 < l := by unfold l; positivity
  have hl' : l < 1 := (div_lt_one (by positivity : 0 < 2 * (4 + κ))).mpr (by linarith)
  have hw : 0 < ω := by unfold ω; positivity
  have hw' : ω < 1 := (div_lt_one (by positivity : 0 < 4 * (3 + δ))).mpr (by linarith)
  have he : ω * (4 * (3 + δ)) = δ := div_mul_cancel₀ _ (by positivity)
  have hq : l * (2 * (4 + κ)) = κ := div_mul_cancel₀ _ (by positivity)
  have hm : 0 < δ - ω * (3 + δ) := by linarith only [hδ, he]
  have hc : 0 < (1 - l) * κ - 4 * l := by linarith only [hκ, hq]
  obtain ⟨τ, ht, hu⟩ := exists_between
    (lt_min (mul_pos hl hm) (lt_min (mul_pos hl hη) hc))
  obtain ⟨ha, hb, hd⟩ := lt_min_iff.mp hu |>.imp_right lt_min_iff.mp
  refine ⟨l, ω, τ, ⟨hl, hl', hw, hw', hδ, hm, ht, ha⟩, ?_, hb, hd⟩
  rw [lt_div_iff₀ (by positivity : 0 < 2 * (3 + δ))]
  linarith only [hδ, he]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : ℝ → ℝ → E} {Y : ℝ → E} {c r : ℝ → ℝ}
    {l ω δ τ K B C α M : ℝ}

/-- The same c(S) works for every fixed exterior fraction. The first
argument of P is the cell scale and the second is its projection radius. -/
def ExteriorEstimate (P : ℝ → ℝ → E) (Y : ℝ → E) (c : ℝ → ℝ) (τ : ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ N : ℝ, 0 ≤ N ∧ ∀ᶠ R : ℝ in atTop,
    ∀ S : ℝ, R ≤ S → S ≤ 2 * R →
    ‖P S (ρ * R) - c S • Y (ρ * R)‖ ≤ N * R ^ (-3 - τ)

theorem exterior_of_value {v : ℝ → E} (h : Regime l ω δ τ) (hK : 0 < K) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hr : ∀ᶠ S in atTop, 0 < r S ∧ r S ≤ K * width l S * (S / width l S) ^ ω)
    (hP : ∀ᶠ S in atTop, ‖v S‖ ≤ B * width l S ^ (-3 : ℝ))
    (hfit : ∀ᶠ S in atTop, ∀ t, r S ≤ t →
      ‖P S t - c S • Y t‖ ≤ C * (r S / t) ^ (3 + δ) * ‖v S‖) :
    ExteriorEstimate P Y c τ := by
  intro ρ hρ
  have hp := half_pos hρ
  let η := δ - ω * (3 + δ)
  let D := (K / (ρ / 2)) ^ (3 + δ) * (2 : ℝ) ^ η
  have hd : 0 ≤ D := by unfold D; positivity
  have hsub := cutoff_sublinear (s := width l) (D := 2) h.width_pos h.cutoff_lt_one hK
    ((eventually_ge_atTop 1).mono fun R hR =>
      ⟨width_pos l R, width_upper h.width_lt_one.le hR⟩) (hr.mono fun _ e => e.2) hp
  obtain ⟨s, hs⟩ := eventually_atTop.1 (hr.and (hP.and (hfit.and hsub)))
  refine ⟨C * B * D, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop s] with R hR hs' S hRS hS
  have hS' := hR.trans hRS
  have hu := zero_lt_one.trans_le hS'
  have hv := zero_lt_one.trans_le hR
  obtain ⟨⟨ha, hb⟩, hc, hf, ht⟩ := hs S (hs'.trans hRS)
  have hρS : ρ / 2 * S ≤ ρ * R := by
    linarith only [mul_le_mul_of_nonneg_left hS hρ.le]
  have hg : (r S / (ρ * R)) ^ (3 + δ) ≤ (r S / (ρ / 2 * S)) ^ (3 + δ) :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left ha.le
      (mul_pos hp hu) hρS) (add_pos (by norm_num) h.gap).le
  have hq := cutoff_power hS' (width_pos l S) (width_upper h.width_lt_one.le hS')
    (by norm_num) hK ha.le hb hp h.gap h.margin.le h.power_lt.le
  have hw : S ^ (-3 - τ) ≤ R ^ (-3 - τ) :=
    Real.rpow_le_rpow_of_nonpos hv hRS (by linarith only [h.power])
  calc
    _ ≤ _ := hf _ (ht.trans hρS)
    _ ≤ C * (r S / (ρ / 2 * S)) ^ (3 + δ) * (B * width l S ^ (-3 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hg hC) hc (norm_nonneg _) (by positivity)
    _ = C * B * ((r S / (ρ / 2 * S)) ^ (3 + δ) * width l S ^ (-3 : ℝ)) := by ring
    _ ≤ C * B * (D * R ^ (-3 - τ)) := mul_le_mul_of_nonneg_left
      (hq.trans (mul_le_mul_of_nonneg_left hw hd)) (mul_nonneg hC hB)
    _ = _ := by ring

theorem exterior_estimate (h : Regime l ω δ τ) (hK : 0 < K) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hr : ∀ᶠ S in atTop, 0 < r S ∧ r S ≤ K * width l S * (S / width l S) ^ ω)
    (hP : ∀ᶠ S in atTop, ‖P S (r S)‖ ≤ B * width l S ^ (-3 : ℝ))
    (hfit : ∀ᶠ S in atTop, ∀ t, r S ≤ t →
      ‖P S t - c S • Y t‖ ≤ C * (r S / t) ^ (3 + δ) * ‖P S (r S)‖) :
    ExteriorEstimate P Y c τ :=
  exterior_of_value (v := fun S => P S (r S)) h hK hB hC hr hP hfit

open StressTensor.Mirror (blockRate powerFactor powerFactor_pos fixed_coefficient)

/-- Select coefficients independently of all outer radii using the
rank-one contraction at one fixed dilation; then extract the uniform
power comparison required in (5). -/
theorem exterior_of_mirror (h : Regime l ω δ τ) (hK : 0 < K) (hB : 0 ≤ B)
    (hM : 1 < M) (hgap : blockRate M (3 + δ) < α)
    (hr : ∀ᶠ S in atTop, 0 < r S ∧ r S ≤ K * width l S * (S / width l S) ^ ω)
    (hP : ∀ᶠ S in atTop, ‖P S (r S)‖ ≤ B * width l S ^ (-3 : ℝ))
    (hy : ∀ᶠ S in atTop, 0 < ‖Y (r S)‖)
    (hret : ∀ᶠ S in atTop, ∀ t, r S ≤ t → α * ‖Y t‖ ≤ ‖Y (M * t)‖)
    (hmono : ∀ᶠ S in atTop, ∀ u t, r S ≤ u → u ≤ t → ∀ d : ℝ,
      ‖P S t - d • Y t‖ ≤ ‖P S u - d • Y u‖)
    (hfit : ∀ᶠ S in atTop, ∀ u, r S ≤ u → ∀ d : ℝ, ∃ e : ℝ,
      ‖P S (M * u) - e • Y (M * u)‖ ≤ blockRate M (3 + δ) * ‖P S u - d • Y u‖) :
    ∃ c, ExteriorEstimate P Y c τ := by
  have he : ∀ᶠ S in atTop, ∃ d : ℝ, ∀ t, r S ≤ t →
      ‖P S t - d • Y t‖ ≤ powerFactor M α (3 + δ) * (r S / t) ^ (3 + δ) * ‖P S (r S)‖ := by
    filter_upwards [hr, hy, hret, hmono, hfit] with S hs hp hu hm hf
    obtain ⟨d, _, hd⟩ := fixed_coefficient (P S) Y hs.1 hM
      (add_pos (by norm_num) h.gap).le hgap hp hu hm hf
    exact ⟨d, hd⟩
  obtain ⟨s, hs⟩ := eventually_atTop.1 he
  let c (S : ℝ) := if a : s ≤ S then (hs S a).choose else 0
  refine ⟨c, exterior_estimate h hK hB (powerFactor_pos hM hgap).le hr hP ?_⟩
  filter_upwards [eventually_ge_atTop s] with S hS
  simpa only [c, dite_eq_left hS] using (hs S hS).choose_spec

end StressTensor.Unit
end
