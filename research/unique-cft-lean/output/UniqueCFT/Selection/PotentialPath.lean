module

public import UniqueCFT.Selection.PotentialTransport
public import UniqueCFT.Selection.PotentialBound
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-! Geometrically decreasing apertures.
For dyadic apertures an angular power error becomes A q^i. Moving one
aperture step in time τ charges the error at i and therefore gives a
summable transport cost regardless of the ultimate aperture. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter Set
open scoped Topology

variable {M : ℕ → ℝ → ℝ} {T L : ℕ → ℕ} {A B q τ : ℝ}

/-- A linearly growing time window has vanishing total geometric error. -/
theorem geometric_window_error (hq : 0 ≤ q) (hq' : q < 1) (hA : 0 ≤ A)
    (hL : ∀ᶠ k in atTop, (L k : ℝ) ≤ B * ((k : ℝ) + 1)) :
    Tendsto (fun k => (L k : ℝ) * (A * q ^ k)) atTop (𝓝 0) := by
  have h₀ := tendsto_pow_atTop_nhds_zero_of_lt_one hq hq'
  have h₁ := tendsto_pow_const_mul_const_pow_of_lt_one 1 hq hq'
  have hlim : Tendsto (fun k : ℕ => B * ((k : ℝ) + 1) * (A * q ^ k)) atTop (𝓝 0) := by
    have ht := (h₁.add h₀).const_mul (B * A)
    rw [add_zero, mul_zero] at ht
    apply ht.congr
    intro k
    simp only [pow_one]
    ring
  apply squeeze_zero' _ _ hlim
  · exact Eventually.of_forall fun k =>
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hA (pow_nonneg hq _))
  · exact hL.mono fun k hk => mul_le_mul_of_nonneg_right hk (mul_nonneg hA (pow_nonneg hq _))

/-- Linear radii and a geometric lower-slope error supply all the single-table
control needed by the real-time excursion criterion. -/
theorem potential_control_of_geometric (hq : 0 ≤ q) (hq' : q < 1) (hA : 0 ≤ A)
    (hpos : ∀ᶠ k in atTop, 0 < L k)
    (hL : ∀ᶠ k in atTop, (L k : ℝ) ≤ B * ((k : ℝ) + 1))
    (hs : ∀ᶠ k in atTop, SlopeControl (M k) (T k) (A * q ^ k)) :
    PotentialControl M T L (fun k => A * q ^ k) :=
  ⟨hs, Eventually.of_forall fun _ => mul_nonneg hA (pow_nonneg hq _),
    hpos, geometric_window_error hq hq' hA hL⟩

/-- The path starts at aperture i and ends one step finer, τ time units
later. On this one path the derivative bound uses the initial aperture. -/
def ApertureStep (M : ℕ → ℝ → ℝ) (τ q A : ℝ) (i : ℕ) (s : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, f 0 = M i s ∧ f τ = M (i + 1) (s + τ) ∧
    ContinuousOn f (Icc 0 τ) ∧ DifferentiableOn ℝ f (Ioo 0 τ) ∧
    ∀ u ∈ Ioo 0 τ, -(A * q ^ i) ≤ deriv f u

/-- The cost of one step is bounded by the current geometric error
multiplied by the duration of that step. -/
theorem ApertureStep.bound {i : ℕ} {s : ℝ} (h : ApertureStep M τ q A i s)
    (hτ : 0 < τ) : M i s ≤ M (i + 1) (s + τ) + A * q ^ i * τ := by
  obtain ⟨f, h0, h1, hc, hd, hl⟩ := h
  obtain ⟨u, hu, he⟩ := exists_deriv_eq_slope f hτ hc hd
  rw [h1, h0, sub_zero] at he
  have hle := (le_div_iff₀ hτ).mp ((hl u hu).trans_eq he)
  linarith only [hle]

/-- A geometric one-step estimate gives an explicit remaining loss.
The accumulated cost has no factor growing with the terminal index. -/
theorem aperture_control_of_paths
    (hτ : 0 < τ) (hq : 0 ≤ q) (hq' : q < 1) (hA : 0 ≤ A)
    (hfit : ∀ᶠ k : ℕ in atTop, (k : ℝ) * τ + 2 ≤ L k)
    (ho : ∀ᶠ k in atTop, ∀ i < k, ∀ s : ℝ, (T k : ℝ) ≤ s → M (i + 1) s ≤ M i s)
    (hp : ∀ᶠ k in atTop, ∀ i < k, ∀ s : ℝ, (T k : ℝ) ≤ s → ApertureStep M τ q A i s) :
    ApertureControl M T L (fun k => (k : ℝ) * τ) (fun i => A * τ / (1 - q) * q ^ i) := by
  refine ⟨fun _ _ hle => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hτ.le,
    ?_, ?_, ?_, ho, ?_⟩
  · simpa only [Nat.cast_zero, zero_mul, sub_zero] using hfit
  · exact fun i => mul_nonneg (div_nonneg (mul_nonneg hA hτ.le) (sub_nonneg.mpr hq'.le))
      (pow_nonneg hq i)
  · simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul (A * τ / (1 - q))
  · filter_upwards [hp] with k hk
    intro i hi s hs
    have hcost : A * τ / (1 - q) * q ^ i - A * τ / (1 - q) * q ^ (i + 1) =
        A * q ^ i * τ := by
      calc
        _ = A * τ / (1 - q) * (1 - q) * q ^ i := by rw [pow_succ]; ring
        _ = _ := by rw [div_mul_cancel₀ _ (sub_pos.mpr hq').ne']; ring
    rw [hcost, show ((i + 1 : ℕ) : ℝ) * τ - i * τ = τ by push_cast; ring]
    exact (hk i hi s hs).bound hτ

/-- Monotonicity in aperture requires a cofinal bound for just one fixed
table, with at most a table-dependent threshold. -/
theorem ApertureControl.cofinal_bounds {D R : ℕ → ℝ} (h : ApertureControl M T L D R)
    {i : ℕ} (hb : CofinalBound (sample (M i))) :
    ∀ᶠ k in atTop, CofinalBound (sample (M k)) := by
  filter_upwards [h.compare, eventually_ge_atTop i] with k hk hi
  apply hb.mono
  filter_upwards [eventually_ge_atTop (T k)] with n hn
  exact (hk i hi n (Nat.cast_le.mpr hn)).1

end UniqueCFT.Selection
end
