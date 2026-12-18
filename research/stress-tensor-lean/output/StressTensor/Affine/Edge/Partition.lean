module

public import StressTensor.Affine.Edge.Sparse
public import StressTensor.Affine.Edge.Difference

/-! The cell volume is always the volume of the full block. A thin mask
changes the number of jump planes but does not change the denominator.
The scale s is measured in lattice units, ρ in observation units. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Edge

open QFTModel.Ising3D UniqueCFT UniqueCFT.Overlap UniqueCFT.Observation.Signal
open StressTensor.Affine.Translation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius axialCorrelation)

variable {D T : Finset Site} {κ : Type} [DecidableEq κ] {ν : CriticalState}
    {π : ↥D → κ} {b : Site → ℝ} {s ρ B C K : ℝ} {d : Fin 3} {L : ℕ}

structure Partition (ν : CriticalState) (π : ↥D → κ) (b : Site → ℝ) (s ρ : ℝ)
    (L : ℕ) (B : ℝ) (d : Fin 3) : Prop where
  scale : 1 ≤ s
  width : 0 < ρ
  nonneg : 0 ≤ B
  strength : ∀ i ∈ D, b i ^ 2 ≤ B / varianceScale ν s
  volume : ∀ k, (sites π k).Nonempty → (s * ρ) ^ 3 ≤ (sites π k).card
  small : ∀ k, ∀ i ∈ sites π k, ∀ j ∈ sites π k, (latticeRadius (j-i) : ℝ) + 1 ≤ s
  planes : ∀ k, Sparse d L (boundary (sites π k) b (Pi.single d 1))

theorem Sparse.reverse {h : Site} (ht : Sparse d L (boundary T b h)) :
    Sparse d L (boundary T b (-h)) := by
  obtain ⟨H, hc, hH⟩ := ht
  refine ⟨H.image (· - h d), Finset.card_image_le.trans hc, fun i hi => ?_⟩
  have hi' : i+h ∈ boundary T b h := by
    rw [mem_boundary, jump, add_sub_cancel_right, sub_ne_zero]
    rw [mem_boundary, jump, sub_neg_eq_add, sub_ne_zero] at hi
    exact hi.symm
  exact Finset.mem_image.mpr ⟨_, hH _ hi', by simp⟩

private theorem cancel_scale {n : ℝ} (hs : 1 ≤ s) (hw : 0 < ρ) (hb : 0 ≤ B)
    (hc : RowControl ν C) (hn : (s * ρ)^3 ≤ n) (L : ℕ) :
    9 * C * (L:ℝ)^2 * (s / Real.sqrt n * (2 * Real.sqrt (B / varianceScale ν s)))^2 *
      s^4 * axialCorrelation ν ⌊s⌋₊ ≤ 36 * C * (L:ℝ)^2 * B / ρ^3 := by
  have hs' := one_pos.trans_le hs
  have hq := axial_pos ν s
  have hB := div_nonneg hb (varianceScale_pos ν hs').le
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hp := hc.1
  have hscale : s^3 / n ≤ 1 / ρ^3 := by
    rw [div_le_div_iff₀ hn' (by positivity), one_mul, ← mul_pow]
    exact hn
  rw [mul_pow _ (2 * _), div_pow, Real.sq_sqrt hn'.le, mul_pow (2:ℝ), Real.sq_sqrt hB]
  calc
    _ = 36 * C * (L:ℝ)^2 * B * (s^3/n) := by
      unfold varianceScale
      field_simp
      ring
    _ ≤ 36 * C * (L:ℝ)^2 * B * (1/ρ^3) := mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = _ := by ring

/-- The same calculation applies to either neighbor direction, even if
the weight changes inside a cell. -/
theorem Partition.coefficient_shift (H : Partition ν π b s ρ L B d)
    (hc : RowControl ν C) {h : Site} (hh : h = Pi.single d 1 ∨ h = -(Pi.single d 1))
    (k : κ) :
    Subgaussian (prior ν D)
      (fun ω => s * coeff π k (shifted D b h ω - signal D b ω))
      (Real.sqrt (36 * C * (L:ℝ)^2 * B / ρ^3)) := by
  have hhalo : ∀ i ∈ D, i + h ∈ stencil D := by
    intro i hi
    rcases hh with rfl | rfl
    · exact plus_mem D hi d
    rw [← sub_eq_add_neg]
    exact minus_mem D hi d
  have hr : latticeRadius h ≤ 1 := by
    refine Finset.sup_le fun i _ => ?_
    rcases hh with rfl | rfl <;> by_cases he : i = d <;> simp [he]
  have hsp : Sparse d L (boundary (sites π k) b h) := by
    rcases hh with rfl | rfl
    · exact H.planes k
    exact (H.planes k).reverse
  have hdiam : Diameter s (boundary (sites π k) b h) := boundary_diameter (H.small k) hr
  have hp := hc.1
  have hρ := H.width
  have hb := H.nonneg
  have hs := one_pos.trans_le H.scale
  rcases (sites π k).eq_empty_or_nonempty with hz | hn
  · have he : UniqueCFT.Sharp.cell π k = ∅ := by
      rw [← Finset.card_eq_zero, ← sites_card, hz, Finset.card_empty]
    simpa only [coeff, he, Finset.sum_empty, zero_div, mul_zero] using
      (Subgaussian.zero (prior_total ν D)).mono
        (Real.sqrt_nonneg (36 * C * (L:ℝ)^2 * B / ρ^3))
  let r := Real.sqrt (B / varianceScale ν s)
  have hweight (i : Site) (hi : i ∈ sites π k) : |b i| ≤ r :=
    Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact H.strength i (sites_subset π k hi))
  refine hsp.proxy H.scale hdiam hc _ (coeff_difference π k b h hhalo s)
    (B := s / Real.sqrt (sites π k).card * (2 * r)) ?_ (Real.sqrt_nonneg _) ?_
  · intro i _
    rw [abs_mul, abs_of_nonneg (show 0 ≤ s / Real.sqrt (sites π k).card by positivity)]
    exact mul_le_mul_of_nonneg_left (jump_bound (Real.sqrt_nonneg _) hweight i) (by positivity)
  rw [Real.sq_sqrt (by positivity)]
  exact cancel_scale H.scale H.width hb hc (H.volume k hn) L

variable [Fintype κ]

/-- A uniform square exponential moment for a complete translated low
report in the actual finite prior. No Gaussian comparison is assumed. -/
theorem Partition.shift_square (H : Partition ν π b s ρ L B d)
    (hc : RowControl ν C) {h : Site} (hh : h = Pi.single d 1 ∨ h = -(Pi.single d 1))
    (hK : 0 < K)
    (hk : 4 * (Fintype.card κ:ℝ) * (36 * C * (L:ℝ)^2 * B / ρ^3) ≤ K) :
    (∑ ω, prior ν D ω *
      Real.exp (s^2 * ‖block π (shifted D b h ω - signal D b ω)‖^2 / K)) ≤ Real.sqrt 2 := by
  have hp := hc.1
  have hw := H.width
  have hb := H.nonneg
  exact projected_square π ν (fun ω => shifted D b h ω - signal D b ω)
    (H.coefficient_shift hc hh) hK (by rwa [Real.sq_sqrt (by positivity)])

end StressTensor.Affine.Edge
end
