module

public import UniqueCFT.Lattice.BubblePower
import NonGaussianQFT.Fourier.Energy
import NonGaussianQFT.Mirror.MMS
import NonGaussianQFT.Scale.Ratio
import NonzeroQFT.AtlasUpperCubeGeometry

/-! The variance scale of a three-dimensional observation window. The
square bubble gives both the row estimate and the gain when the window
has radius much smaller than the nominal observation length. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.Record (bubble)

/-- Susceptibility scale in the axial normalization. -/
def varianceScale (ν : CriticalState) (r : ℝ) : ℝ :=
  r ^ 3 * axialCorrelation ν ⌊r⌋₊

theorem axial_pos (ν : CriticalState) (r : ℝ) : 0 < axialCorrelation ν ⌊r⌋₊ :=
  ν.hasEnergyBound.axial_pos ν.selectionMMS _

theorem varianceScale_pos (ν : CriticalState) {r : ℝ} (hr : 0 < r) :
    0 < varianceScale ν r := mul_pos (pow_pos hr _) (axial_pos ν r)

/-- The square-bubble upper power for the spin exponent gives a uniform
positive power gain for the susceptibility of a smaller window. -/
theorem varianceScale_ratio (ν : CriticalState) :
    ∃ γ A : ℝ, 1 / 2 < γ ∧ γ < 3 / 4 ∧ 0 < A ∧
      ∀ s ℓ : ℝ, 1 ≤ s → s ≤ ℓ →
        varianceScale ν s ≤ A * (s / ℓ) ^ (3 - 2 * γ) * varianceScale ν ℓ := by
  obtain ⟨p, A, hp, hp', hA, h⟩ := TwoPoint.axial_lower_power ν
  refine ⟨p / 2, A, by linarith, by linarith, hA, fun s ℓ hs hℓ => ?_⟩
  have hs' := zero_lt_one.trans_le hs
  have hℓ' := hs'.trans_le hℓ
  have he : s ^ 3 = ((s / ℓ) ^ (3 - 2 * (p / 2)) * ℓ ^ 3) * (s / ℓ) ^ p := by
    rw [mul_right_comm, ← Real.rpow_add (div_pos hs' hℓ'),
      show 3 - 2 * (p / 2) + p = ((3 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    field_simp
  unfold varianceScale
  rw [he, mul_assoc]
  apply (mul_le_mul_of_nonneg_left (h s ℓ hs hℓ) (by positivity)).trans_eq
  ring

/-- The translated finite coordinate set fits into an ordinary centered
box. Both the cardinality and all squared-correlation rows are controlled
by that same box, including the diagonal term. -/
theorem translated_box_bounds (ν : CriticalState) {R : ℝ} (hR : 1 ≤ R)
    {ι : Type*} [Fintype ι] (x : ι → Site) (hx : Function.Injective x)
    (hdiam : ∀ i j, (latticeRadius (x j - x i) : ℝ) ≤ R) :
    (Fintype.card ι : ℝ) ≤ 27 * R ^ 3 ∧
    ∀ i, (∑ j, spinCorrelation ν (x j - x i) ^ 2) ≤ bubble ν ⌊R⌋₊ := by
  classical
  have hs (i : ι) (f : Site → ℝ) (hf : ∀ y, 0 ≤ f y) :
      (∑ j, f (x j - x i)) ≤ ∑ y ∈ box ⌊R⌋₊, f y := by
    let g := fun j => x j - x i
    have hgi : Function.Injective g := fun _ _ e => hx (sub_left_inj.mp e)
    have hsub : Finset.univ.image g ⊆ box ⌊R⌋₊ := by
      intro y hy
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact mem_box_iff_latticeRadius_le.mpr (Nat.le_floor (hdiam i j))
    rw [← Finset.sum_image hgi.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => hf y)
  refine ⟨?_, fun i => hs i _ (fun y => sq_nonneg (spinCorrelation ν y))⟩
  cases isEmpty_or_nonempty ι with
  | inl hi =>
    simp only [Fintype.card_of_isEmpty, Nat.cast_zero]
    have hR' := zero_le_one.trans hR
    positivity
  | inr hi =>
    have hcard : (Fintype.card ι : ℝ) ≤ ((box ⌊R⌋₊).card : ℝ) := by
      simpa using hs hi.some (fun _ => 1) (fun _ => zero_le_one)
    apply hcard.trans
    rw [box_card_cast]
    have he : 2 * (⌊R⌋₊ : ℝ) + 1 ≤ 3 * R := by
      linarith only [hR, Nat.floor_le (zero_le_one.trans hR)]
    refine (pow_le_pow_left₀ (by positivity) he 3).trans_eq ?_
    ring

/-- A fixed enlargement of the window only changes the common constant
in its volume and bubble bounds. -/
theorem window_bounds (ν : CriticalState) (L : ℝ) (hL : 0 < L) :
    ∃ D : ℝ, 0 < D ∧ ∀ s : ℝ, 1 ≤ s →
      ∀ {ι : Type*} [Fintype ι] (x : ι → Site), Function.Injective x →
        (∀ i j, (latticeRadius (x j - x i) : ℝ) ≤ L * s) →
        (Fintype.card ι : ℝ) ≤ D * s ^ 3 ∧
        ∀ i, (∑ j, spinCorrelation ν (x j - x i) ^ 2) ≤
          D * s ^ 3 * axialCorrelation ν ⌊s⌋₊ ^ 2 := by
  obtain ⟨_, C, _, hC, hb⟩ := TwoPoint.bubble_axial_real ν
  let T := L + 1
  have hT : 1 ≤ T := le_add_of_nonneg_left hL.le
  have hT' := zero_lt_one.trans_le hT
  refine ⟨max 27 C * T ^ 3, by positivity, ?_⟩
  intro s hs ι inst x hx hdiam
  have hs' := zero_lt_one.trans_le hs
  have ht : s ≤ T * s := le_mul_of_one_le_left hs'.le hT
  have hr := hs.trans ht
  obtain ⟨hn, hrow⟩ := translated_box_bounds ν hr x hx (fun i j =>
    (hdiam i j).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hs'.le))
  constructor
  · apply hn.trans
    rw [mul_pow, ← mul_assoc]
    gcongr
    exact le_max_left _ _
  · intro i
    apply ((hrow i).trans (hb _ hr).2).trans
    rw [mul_pow, ← mul_assoc]
    have hq := ν.axial_antitone (Nat.floor_mono ht)
    have hp := axial_pos ν (T * s)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (by positivity)) (by positivity))
      (pow_le_pow_left₀ hp.le hq _) (sq_nonneg _) (by positivity)

end UniqueCFT.Overlap
end
