module

public import StressTensor.Local.Screen.Fatou
public import UniqueCFT.Lattice.ExternalField.Screening

/-! Uniform mean decay for a posterior band in the infinite free state.
The data may be sampled at other signal strengths, including zero, with
no comparison of the two report densities. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Screen

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Filter MeasureTheory UniqueCFT UniqueCFT.Mixing UniqueCFT.Observation UniqueCFT.Overlap

variable (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)
    {A c ℓ : ℝ} {o : Site} {r R d : ℕ}

theorem sensor_upper (hA : 0 < A) (hb : ∀ i ∈ D, varianceScale ν ℓ * (b i)^2 ≤ A)
    (n : ℕ) (i : ↥(box n)) : varianceScale ν ℓ * ‖sensor D b n i‖^2 ≤ A := by
  by_cases hi : i.val ∈ D
  · rw [sensor_norm_sq D b n i hi]
    exact hb i.val hi
  · rw [sensor, dite_eq_right hi, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact hA.le

theorem sensor_lower
    (hs : ∀ i : Site, r + d ≤ latticeRadius (i - o) → latticeRadius (i - o) + d ≤ R →
      (∀ j, i j % 2 = 0) → i ∈ D ∧ c ≤ varianceScale ν ℓ * (b i)^2)
    (n : ℕ) (i : ↥(box n)) (hi : i ∈ reportSet (box n) o r R d) :
    c ≤ varianceScale ν ℓ * ‖sensor D b n i‖^2 := by
  obtain ⟨hl, hu, he⟩ := mem_reportSet.mp hi
  obtain ⟨hiD, hb⟩ := hs _ hl hu he
  rw [sensor_norm_sq D b n i hiD]
  exact hb

theorem mean_residual_le (b' : Site → ℝ) {L B : ℝ} (hr : r < R)
    (hL : ∀ n y, cost D b o r R n y ≤ L) (hB : 0 ≤ B)
    (h : ∀ᶠ n in atTop,
      (∫ g, bandCost (box n) o r R g ∂Gibbs.arrayFieldLaw (sensor D b n) (sensor D b' n)) ≤ B) :
    (∫ y, residual D b o r R y ∂reportLaw (Affine.prior ν D) (Affine.signal D b')) ≤ B := by
  refine mean_liminf (q := boxDensity D b') (f := cost D b o r R)
    (Mixture.isDensity _ _ (Affine.prior_nonneg ν D) (Affine.prior_total ν D))
    (fun y => (Mixture.density_pos _ _ (Affine.prior_nonneg ν D) (Affine.prior_total ν D) y).le)
    (fun n => Mixture.isDensity _ _ (Gibbs.gridPrior_nonneg _) (Gibbs.gridPrior_sum _))
    (fun n => (Mixture.continuous_density _ _).measurable)
    (fun n y => (boxDensity_pos D b' n y).le) (tendsto_density ν D b')
    (measurable_cost D b o r R) (cost_nonneg D b o r R hr) hL hB ?_
  filter_upwards [h] with n hn
  rw [Gibbs.arrayFieldLaw, integral_map (Sharp.measurable_field id _).aemeasurable
    (Sharp.measurable_cost _ _ _ _).aestronglyMeasurable] at hn
  exact hn

/-- The bound is uniform over all finite supports D. Only the indicated
even sites in the middle of the annulus need a positive observation dose. -/
theorem exists_mean_decay (k : ℕ) (hk : 0 < k) {c A A' N : ℝ}
    (hc : 0 < c) (hA : 0 < A) (hA' : 0 < A') (hN : 0 ≤ N) :
    ∃ (n : ℕ) (C L : ℝ), 1 ≤ n ∧ 0 < C ∧ 0 ≤ L ∧
    ∀ (D : Finset Site) (b : Site → ℝ) (o : Site) (r R d : ℕ) (ℓ : ℝ),
      (n : ℝ) ≤ ℓ → n ≤ d → r + 4 * d ≤ R → R ≤ k * d →
      (∀ i ∈ D, varianceScale ν ℓ * (b i)^2 ≤ A) →
      (∀ i : Site, r + d ≤ latticeRadius (i - o) → latticeRadius (i - o) + d ≤ R →
        (∀ j, i j % 2 = 0) → i ∈ D ∧ c ≤ varianceScale ν ℓ * (b i)^2) →
      (∀ m y, cost D b o r R m y ≤ L) ∧
      ∀ b' : Site → ℝ, (∀ i ∈ D, varianceScale ν ℓ * (b' i)^2 ≤ A') →
        (∫ y, residual D b o r R y ∂reportLaw (Affine.prior ν D) (Affine.signal D b')) ≤
          C * ((R : ℝ) / ℓ)^(-N) := by
  obtain ⟨n, C, hn, hC, hm⟩ := exists_band_decay ν k hk zero_lt_one hc hA hA' hN
  obtain ⟨a, L, _, hL, hl⟩ := exists_bandCost_bound ν k hk
  refine ⟨max n a, C, L, hn.trans (le_max_left _ _), hC, hL, ?_⟩
  intro D b o r R d ℓ hℓ hd hr hR hb hs
  have hnℓ : (n : ℝ) ≤ ℓ := (Nat.cast_le.mpr (le_max_left n a)).trans hℓ
  have hℓ' := (Nat.cast_pos.mpr hn).trans_le hnℓ
  have hr' : r < R := by omega
  have hwidth : d ≤ R - r := by omega
  have hsize := hr'.le.trans (hR.trans (Nat.mul_le_mul_left k hwidth))
  have hcost : ∀ m y, cost D b o r R m y ≤ L :=
    fun m y => hl (box m) o r R (by omega) hsize _
  refine ⟨hcost, ?_⟩
  intro b' hb'
  refine mean_residual_le ν D b b' hr' hcost
    (mul_nonneg hC.le (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hℓ'.le) _)) ?_
  filter_upwards [eventually_subset_box (translate o (box R))] with m hbox
  exact hm (box m) (box m) o r R d ℓ ℓ hnℓ hnℓ (by omega) hr hR hbox
    (sensor D b m) (sensor D b' m) (paired D b b' m hℓ') (sensor_upper ν D b hA hb m)
    (sensor_upper ν D b' hA' hb' m) (sensor_lower ν D b hs m)

end StressTensor.Local.Screen
end
