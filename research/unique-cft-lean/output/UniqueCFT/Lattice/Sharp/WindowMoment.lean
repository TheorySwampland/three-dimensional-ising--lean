module

public import UniqueCFT.Lattice.Sharp.WindowScale
import UniqueCFT.Lattice.Observation.CellSupport
import Mathlib.Algebra.Order.Chebyshev
import NonzeroQFT.SelectionGibbs

/-!
# A uniform second moment for sparse magnetic windows

For bounded coefficients on a set of bounded physical diameter, the
second moment is controlled by the number of sites times the volume
per site. In particular no regularity or connectedness is required of
the selected window.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sharp

open MeasureTheory Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius axialCorrelation spinCorrelation)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState (correlate spinCorrelation_nonneg)

theorem continuous_spinValue (i : Site) : Continuous (fun σ : SpinConfiguration => spinValue σ i) :=
  (continuous_of_discreteTopology : Continuous (fun b : Bool => if b then (1 : ℝ) else -1)).comp
    (continuous_apply i)

theorem spin_sum_square (ν : CriticalState) (T : Finset Site) (w : Site → ℝ) :
    (∫ σ, (∑ i ∈ T, w i * spinValue σ i)^2 ∂ν.val.toMeasure) =
      ∑ i ∈ T, ∑ j ∈ T, w i * w j * spinCorrelation ν (j - i) := by
  have hi (i j : Site) : Integrable (fun σ =>
      w i * spinValue σ i * (w j * spinValue σ j)) ν.val.toMeasure :=
    (((continuous_spinValue i).const_mul (w i)).mul
      ((continuous_spinValue j).const_mul (w j))).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [sq, Finset.sum_mul_sum]
  rw [integral_finsetSum T (fun i _ => integrable_finsetSum T (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum T (fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_mul_mul_comm (w i) _ (w j), integral_const_mul]
  exact congrArg (w i * w j * ·) (correlate ν i j)

private theorem weighted_row (ν : CriticalState) {T : Finset Site} {w : Site → ℝ}
    (hw : ∀ i ∈ T, |w i| ≤ 1) (i : Site) (hi : i ∈ T) :
    (∑ j ∈ T, w i * w j * spinCorrelation ν (j - i)) ≤ ∑ j ∈ T, spinCorrelation ν (j - i) := by
  refine Finset.sum_le_sum fun j hj => mul_le_of_le_one_left (spinCorrelation_nonneg ν _) ?_
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hw i hi)).trans (hw j hj)

private theorem row_bound (ν : CriticalState) {R : ℝ} (hR : 0 < R) :
    ∃ D : ℝ, 0 < D ∧ ∀ (a : ℝ), 0 < a → a ≤ 1 →
      ∀ T : Finset Site, (∀ i ∈ T, ∀ j ∈ T, dist (latticePoint a i) (latticePoint a j) ≤ R) →
      ∀ i ∈ T, (∑ j ∈ T, spinCorrelation ν (j - i)) ≤ D * (1 / a)^3 * axialCorrelation ν ⌊1 / a⌋₊ := by
  obtain ⟨D, hD, hb⟩ := Overlap.window_bounds.{0} ν R hR
  refine ⟨D, hD, ?_⟩
  intro a ha ha' T hT i hi
  have hd (k j : ↥T) : (latticeRadius (j.val - k.val) : ℝ) ≤ R * (1 / a) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀' ha, ← Observation.site_distance ha]
    exact hT _ j.property _ k.property
  obtain ⟨hn, hr⟩ := hb _ ((one_le_div ha).mpr ha') _ Subtype.val_injective hd
  have hq := Overlap.axial_pos ν (1 / a)
  let he (j : ↥T) := spinCorrelation ν (j.val - i)
  rw [← Finset.sum_attach T (fun j => spinCorrelation ν (j - i))]
  have hsq : (∑ j : ↥T, he j) ^ 2 ≤ (Fintype.card ↥T : ℝ) * ∑ j : ↥T, (he j)^2 := by
    rw [← Finset.card_univ]
    exact sq_sum_le_card_mul_sum_sq
  apply le_of_sq_le_sq _ (by positivity)
  exact (hsq.trans (mul_le_mul hn (hr ⟨i, hi⟩)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))).trans_eq (by ring)

theorem exists_window_moment_right (ν : CriticalState) (p : NormalizationTest)
    {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ),
      ∀ T : Finset Site, (∀ i ∈ T, ∀ j ∈ T, dist (latticePoint a i) (latticePoint a j) ≤ R) →
      ∀ w : Site → ℝ, (∀ i ∈ T, |w i| ≤ 1) →
      (∫ σ, (a^3 / normalization ν p a * ∑ i ∈ T, w i * spinValue σ i)^2 ∂ν.val.toMeasure)
        ≤ C * a^3 * T.card := by
  obtain ⟨D, hD, hb⟩ := row_bound ν hR
  obtain ⟨M, hM, hm⟩ := exists_axial_normalization ν p
  refine ⟨D * M, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds (zero_lt_one : (0 : ℝ) < 1)), hm] with a ha ha' h
  change 0 < a at ha
  intro T hT w hw
  simp only [mul_pow, integral_const_mul, spin_sum_square]
  have hr (i : Site) (hi : i ∈ T) := (weighted_row ν hw i hi).trans
    ((hb a ha ha' T hT i hi).trans (mul_le_mul_of_nonneg_left h (by positivity)))
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hr) (sq_nonneg _)) ?_
  rw [Finset.sum_const, nsmul_eq_mul, div_pow]
  by_cases hn : normalization ν p a = 0
  · rw [hn, zero_pow (by decide), div_zero, zero_mul]
    positivity
  exact le_of_eq (by field_simp)

theorem exists_window_moment {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a : ℕ → ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      ∀ T : Finset Site,
      (∀ i ∈ T, ∀ j ∈ T, dist (latticePoint (a n) i) (latticePoint (a n) j) ≤ R) →
      ∀ w : Site → ℝ, (∀ i ∈ T, |w i| ≤ 1) →
      (∫ σ, ((a n)^3 / normalization ν p (a n) * ∑ i ∈ T, w i * spinValue σ i)^2 ∂ν.val.toMeasure)
        ≤ C * (a n)^3 * T.card := by
  obtain ⟨C, hC, h⟩ := exists_window_moment_right ν p hR
  have ht : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hμ.1.2, Eventually.of_forall hμ.1.1⟩
  exact ⟨C, hC, ht.eventually h⟩

end UniqueCFT.Sharp

end
