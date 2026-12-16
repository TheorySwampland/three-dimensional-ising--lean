module

public import IsingI.FourPoint.Basic
public import PositiveFourth.Selection
import NonGaussianQFT.Fourier.Energy
import NonGaussianQFT.Mirror.MMS
import NonGaussianQFT.Scale.Ratio
import NonGaussianQFT.Bubble

/-! Uniform lower bounds for the fourth deficit on the selected radii.

A translated observation cube has at least R³ sites and diameter R. Its
displacements from the four labels lie between radii R and (2K+2)R.
Thus each row of the square bubble fits in the original record box. -/

@[expose] public section
noncomputable section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- A cube of side R beyond all four labels, with center of the label box
arbitrary. Translating in all three coordinates avoids rounding radii. -/
private theorem observation_cube (K R : ℕ) (a : Site) (z : Fin 4 → Site)
    (hz : ∀ i, z i - a ∈ box (K * R)) :
    ∃ S : Finset Site, (R : ℝ)^3 ≤ S.card ∧
      (∀ x ∈ S, ∀ y ∈ S, y - x ∈ box R) ∧
      ∀ i, ∀ x ∈ S, R ≤ latticeRadius (x - z i) ∧ x - z i ∈ box ((2 * K + 2) * R) := by
  let b : Site := fun j => a j + (↑(K * R) : ℤ) + R
  let S : Finset Site := Fintype.piFinset fun j => Finset.Icc (b j) (b j + R)
  have hcoord (x : Site) (hx : x ∈ S) (j : Fin 3) :
      b j ≤ x j ∧ x j ≤ b j + R :=
    Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx j)
  refine ⟨S, ?_, ?_, ?_⟩
  · have hside (j : Fin 3) : (Finset.Icc (b j) (b j + R)).card = R + 1 := by
      rw [Int.card_Icc]
      omega
    have hc : S.card = (R + 1)^3 := by simp [S, hside]
    rw [hc, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.le_succ _)) _
  · intro x hx y hy
    refine Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_
    have hx' := hcoord x hx j
    have hy' := hcoord y hy j
    simp only [Pi.sub_apply]
    omega
  · intro i x hx
    have hd (j : Fin 3) : (R : ℤ) ≤ (x - z i) j ∧
        (x - z i) j ≤ (↑((2 * K + 2) * R) : ℤ) := by
      have h := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (hz i) j)
      have hx' := hcoord x hx j
      rw [add_mul, mul_assoc]
      simp only [b, Pi.sub_apply] at h hx' ⊢
      omega
    constructor
    · refine le_trans ?_ (Finset.le_sup (f := fun j => ((x - z i) j).natAbs)
        (Finset.mem_univ (0 : Fin 3)))
      have hh := hd 0
      omega
    · refine Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_
      have hh := hd j
      omega

/-- Bound the two-point function below throughout the enlarged cube and
above on the exterior of the original cube. -/
theorem correlation_comparison (ν : CriticalState) (M : ℕ) (hM : 0 < M) :
    ∃ b : ℝ, 0 < b ∧ ∀ R : ℕ, 0 < R → ∀ x : Site,
      (x ∈ box (M * R) → b * (boxSusceptibility ν R / (R : ℝ)^3) ≤ spinCorrelation ν x) ∧
      (R ≤ latticeRadius x → spinCorrelation ν x ≤ 27 * (boxSusceptibility ν R / (R : ℝ)^3)) := by
  obtain ⟨A, hA, hlow⟩ :=
    ν.hasEnergyBound.exists_susceptibility_le_spinCorrelation ν.selectionMMS
  refine ⟨(A * (M : ℝ)^3)⁻¹, by positivity, ?_⟩
  intro R hR x
  have hr : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  constructor
  · intro hx
    have hsub : box R ⊆ box (M * R) := fun _ hy =>
      mem_box_iff_latticeRadius_le.mpr
        ((mem_box_iff_latticeRadius_le.mp hy).trans (Nat.le_mul_of_pos_left _ hM))
    have hχ : boxSusceptibility ν R ≤ boxSusceptibility ν (M * R) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => ν.spinCorrelation_nonneg y
    rw [inv_mul_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    exact (hχ.trans (hlow _ (Nat.mul_pos hM hR) x hx)).trans_eq (by push_cast; ring)
  · intro hx
    refine (ν.selectionMMS.upper x).trans ((ν.selectionMMS.antitone hx).trans ?_)
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
    exact ν.selectionMMS.axial_cube_le R hR

/-- The row based at x uses only displacements inside the radius R box. -/
private theorem bubble_sum_le (ν : CriticalState) {R : ℕ} (hR : 0 < R)
    {C : ℝ} (hC : 0 < C)
    (hb : (∑ x ∈ box R, spinCorrelation ν x ^ 2) ≤
      C * boxSusceptibility ν R ^ 2 / (R : ℝ)^3)
    (S : Finset Site) (hcard : (R : ℝ)^3 ≤ S.card)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, y - x ∈ box R) :
    (∑ x ∈ S, ∑ y ∈ S, spinCorrelation ν (y - x) ^ 2) ≤
      (S.card : ℝ) * (C * S.card * (boxSusceptibility ν R / (R : ℝ)^3)^2) := by
  classical
  have hr : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hrow (x : Site) (hx : x ∈ S) :
      (∑ y ∈ S, spinCorrelation ν (y - x) ^ 2) ≤
        C * (S.card : ℝ) * (boxSusceptibility ν R / (R : ℝ)^3)^2 := by
    calc
      _ ≤ ∑ w ∈ box R, spinCorrelation ν w ^ 2 := by
        rw [← Finset.sum_image (f := fun w => spinCorrelation ν w ^ 2)
          (g := fun y => y - x) (s := S) (by intro i _ j _ h; simpa using h)]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
        intro w hw
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
        exact hdiam x hx y hy
      _ ≤ C * boxSusceptibility ν R ^ 2 / (R : ℝ)^3 := hb
      _ = C * (R : ℝ)^3 * (boxSusceptibility ν R / (R : ℝ)^3)^2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hC.le) (sq_nonneg _)
  exact (Finset.sum_le_sum hrow).trans_eq (by simp)

/-- Cancel the two powers of the observation volume and six powers of
the average correlation in the lattice inequality. -/
private theorem deficit_arithmetic {b C q n D B : ℝ} (hC : 0 < C)
    (hq : 0 < q) (hn : 0 < n) (hD : 0 ≤ D)
    (h : (n * (b * q)^4)^2 ≤ 9 * D * (27 * q)^4 * B)
    (hB : B ≤ n * (C * n * q^2)) :
    b^8 / (9 * 27^4 * C) * q^2 ≤ D := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < n^2 * q^6 by positivity)
  calc
    _ = (n * (b * q)^4)^2 := by ring
    _ ≤ 9 * D * (27 * q)^4 * B := h
    _ ≤ 9 * D * (27 * q)^4 * (n * (C * n * q^2)) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _ := by ring

/-- A common constant works at every radius satisfying the given square
bubble bound, for all four labels in any translate of the enlarged cube.
No separation or distinctness assumption on the labels is needed. -/
theorem spinDeficit_lower_of_bubble {ν : CriticalState} (hlat : HasLatticeBubble ν)
    {C : ℝ} (hC : 0 < C) (K : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 0 < R →
      (∑ x ∈ box R, spinCorrelation ν x ^ 2) ≤
         C * boxSusceptibility ν R ^ 2 / (R : ℝ)^3 →
      ∀ (a : Site) (z : Fin 4 → Site), (∀ i, z i - a ∈ box (K * R)) →
        c * (boxSusceptibility ν R / (R : ℝ)^3)^2 ≤ spinDeficit ν z := by
  obtain ⟨b, hb, hcomp⟩ := correlation_comparison ν (2 * K + 2) (by omega)
  refine ⟨b^8 / (9 * 27^4 * C), by positivity, ?_⟩
  intro R hR hB a z hz
  obtain ⟨S, hcard, hdiam, hdist⟩ := observation_cube K R a z hz
  let q := boxSusceptibility ν R / (R : ℝ)^3
  have hq : 0 < q := div_pos (ν.boxSusceptibility_pos R) (by positivity)
  have hn : 0 < (S.card : ℝ) := lt_of_lt_of_le (by positivity) hcard
  exact deficit_arithmetic hC hq hn (spinDeficit_nonneg ν z)
    (hlat z S (b * q) (27 * q) (by positivity) (by positivity)
      (fun i x hx => (hcomp R hR _).1 (hdist i x hx).2)
      (fun i x hx => (hcomp R hR _).2 (hdist i x hx).1))
    (bubble_sum_le ν hR hC hB S hcard hdiam)

/-- On every selected radius, uniformly in four labels in the given box. -/
theorem spinDeficit_lower {ν : CriticalState} {N : ℕ → ℕ}
    (hb : BubbleScales ν N) (hlat : HasLatticeBubble ν) (K : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, ∀ z : Fin 4 → Site, (∀ i, z i ∈ box (K * N j)) →
      c * (boxSusceptibility ν (N j) / (N j : ℝ)^3)^2 ≤ spinDeficit ν z := by
  obtain ⟨C, hC, hB⟩ := hb.bound
  obtain ⟨c, hc, h⟩ := spinDeficit_lower_of_bubble hlat hC K
  refine ⟨c, hc, fun j z hz => h _ (lt_of_lt_of_le (by decide) (hb.two_le j))
    (hB j) 0 z ?_⟩
  simpa using hz

/-- Direct historical-record version, measuring the diameter relative to
the first label. It also covers translated boxes far from the origin. -/
theorem spinDeficit_lower_of_record {ν : CriticalState} (hlat : HasLatticeBubble ν)
    {δ : ℝ} (hδ : 0 < δ) (K : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 2 ≤ R →
      (∀ r : ℕ, 0 < r → r ≤ R →
        boxSusceptibility ν r ^ 2 / (r : ℝ) ^ (3 + δ : ℝ) ≤
          boxSusceptibility ν R ^ 2 / (R : ℝ) ^ (3 + δ : ℝ)) →
      ∀ z : Fin 4 → Site, (∀ i, latticeRadius (z i - z 0) ≤ K * R) →
        c * (boxSusceptibility ν R / (R : ℝ)^3)^2 ≤ spinDeficit ν z := by
  obtain ⟨C, hC, hB⟩ := ν.exists_bubble_bound_of_record hδ
  obtain ⟨c, hc, h⟩ := spinDeficit_lower_of_bubble hlat hC K
  exact ⟨c, hc, fun R hR hrec z hz => h R (by omega) (hB R hR hrec) (z 0) z
    (fun i => mem_box_iff_latticeRadius_le.mpr (hz i))⟩

end IsingI
end
