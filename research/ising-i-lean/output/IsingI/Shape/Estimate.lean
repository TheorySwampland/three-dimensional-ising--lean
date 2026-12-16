module

public import IsingI.Shape.Basic
public import IsingI.FourPoint
import IsingI.WireBound.Geometry

/-! Bounds on an ordered quartet with two distinct observation scales.
One pair product suffices for the upper estimate. For the lower estimate
the bubble is only needed at the smaller of the two scales. -/

@[expose] public section
noncomputable section
namespace IsingI.Shape

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open BoxHit

private theorem spin_upper (ν : CriticalState) {s : ℕ} (hs : 2 ≤ s) (x : Site)
    (hx : s ≤ max 2 (2 * latticeRadius x)) :
    spinCorrelation ν x ≤ 216 * density ν s := by
  by_cases hzero : latticeRadius x = 0
  · have hs' : s = 2 := by omega
    subst s
    have hχ : spinCorrelation ν x ≤ boxSusceptibility ν 2 :=
      Finset.single_le_sum (f := spinCorrelation ν) (fun y _ => ν.spinCorrelation_nonneg y)
        (mem_box_iff_latticeRadius_le.mpr (by omega))
    norm_num [density]
    linarith only [hχ, ν.spinCorrelation_nonneg x]
  let t := (s + 1) / 2
  have ht : 0 < t := by unfold t; omega
  have hts : t ≤ s := by unfold t; omega
  have htx : t ≤ latticeRadius x := by unfold t; omega
  have hsub : box t ⊆ box s := fun _ hy =>
    mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hy).trans hts)
  have hχ : boxSusceptibility ν t ≤ boxSusceptibility ν s :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => ν.spinCorrelation_nonneg y
  have hst : (s : ℝ) ≤ 2 * (t : ℝ) := by
    exact_mod_cast (show s ≤ 2 * t by unfold t; omega)
  have hp : 0 < s := by omega
  refine (ν.selectionMMS.upper x).trans ((ν.selectionMMS.antitone htx).trans ?_)
  rw [density, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
  calc
    _ ≤ (2 * (t : ℝ))^3 * axialCorrelation ν t :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hst _)
        (ν.spinCorrelation_nonneg _)
    _ = 8 * ((t : ℝ)^3 * axialCorrelation ν t) := by ring
    _ ≤ 8 * (27 * boxSusceptibility ν t) :=
      mul_le_mul_of_nonneg_left (ν.selectionMMS.axial_cube_le t ht) (by norm_num)
    _ ≤ _ := by linarith only [hχ]

/-- The chosen pairing is 02 | 13. The long distance is at most twice
the distance between labels 1 and 3 by the closest-pair ordering. -/
theorem minPair_le (ν : CriticalState) {z : Fin 4 → Site} (hz : Ordered z) :
    minPair ν z ≤ 216 ^ 2 * (density ν (R z) * density ν (T z)) := by
  have h₁ := spin_upper ν (two_le_R z) (z 2 - z 0) (by unfold R; omega)
  have h₂ := spin_upper ν (two_le_T z) (z 3 - z 1) (by
    have ht := WireBound.radius_triangle (z 3) (z 1) (z 0)
    have h := hz.2.2
    unfold T
    omega)
  refine le_trans ((min_le_right _ _).trans (min_le_left _ _)) ?_
  refine (mul_le_mul h₁ h₂ (ν.spinCorrelation_nonneg _)
    ((ν.spinCorrelation_nonneg _).trans h₁)).trans_eq ?_
  ring

/-- Sum a row of the squared kernel by translating to the common
displacement box. No assumption is made on the shape of S. -/
private theorem row_bound (ν : CriticalState) {r : ℕ} (hr : 0 < r)
    {C : ℝ} (hC : 0 < C)
    (hb : (∑ x ∈ box r, spinCorrelation ν x ^ 2) ≤
      C * boxSusceptibility ν r ^ 2 / (r : ℝ)^3)
    {S : Finset Site} (hcard : (r : ℝ)^3 ≤ S.card)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, y - x ∈ box r) :
    (∑ x ∈ S, ∑ y ∈ S, spinCorrelation ν (y - x) ^ 2) ≤
      C * (S.card : ℝ)^2 * density ν r ^ 2 := by
  have hrow (x : Site) (hx : x ∈ S) :
      (∑ y ∈ S, spinCorrelation ν (y - x) ^ 2) ≤ C * S.card * density ν r ^ 2 := by
    calc
      _ ≤ ∑ w ∈ box r, spinCorrelation ν w ^ 2 := by
        rw [← Finset.sum_image (f := fun w => spinCorrelation ν w ^ 2)
          (g := fun y => y - x) (s := S) (by intro i _ j _ h; simpa using h)]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
        intro w hw
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
        exact hdiam x hx y hy
      _ ≤ C * boxSusceptibility ν r ^ 2 / (r : ℝ)^3 := hb
      _ = C * (r : ℝ)^3 * density ν r ^ 2 := by
        have hp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
        unfold density
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hC.le) (sq_nonneg _)
  refine (Finset.sum_le_sum hrow).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

theorem prod_leg (ν : CriticalState) (z : Fin 4 → Site) (a : ℝ) :
    (∏ i, a * leg ν z i) = a ^ 4 * (density ν (R z) ^ 3 * density ν (T z)) := by
  rw [Fin.prod_univ_four]
  norm_num [leg]
  ring

private theorem cancel_window {n l u C D q p B : ℝ}
    (hn : 0 < n) (hu : 0 < u) (hC : 0 < C) (hD : 0 ≤ D) (hq : 0 < q) (hp : 0 < p)
    (h : (n * (l ^ 4 * (q ^ 3 * p))) ^ 2 ≤ 9 * D * (u ^ 4 * (q ^ 3 * p)) * B)
    (hb : B ≤ C * n ^ 2 * q ^ 2) :
    l ^ 8 / (9 * C * u ^ 4) * (q * p) ≤ D := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < n ^ 2 * q ^ 5 * p by positivity)
  calc
    _ = (n * (l ^ 4 * (q ^ 3 * p))) ^ 2 := by ring
    _ ≤ 9 * D * (u ^ 4 * (q ^ 3 * p)) * B := h
    _ ≤ 9 * D * (u ^ 4 * (q ^ 3 * p)) * (C * n ^ 2 * q ^ 2) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

/-- Three comparable short legs and one leg at scale T. The denominator
of the second-moment estimate costs two powers at the shorter scale. -/
theorem lower_on_window (ν : CriticalState) (z : Fin 4 → Site) {C l u : ℝ}
    (hC : 0 < C) (hl : 0 < l) (hu : 0 < u)
    (hb : (∑ x ∈ box (R z), spinCorrelation ν x ^ 2) ≤
      C * boxSusceptibility ν (R z) ^ 2 / (R z : ℝ)^3)
    {S : Finset Site} (hcard : (R z : ℝ)^3 ≤ S.card)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, y - x ∈ box (R z))
    (hlo : ∀ i, ∀ x ∈ S, l * leg ν z i ≤ spinCorrelation ν (x - z i))
    (hhi : ∀ i, ∀ x ∈ S, spinCorrelation ν (x - z i) ≤ u * leg ν z i) :
    l ^ 8 / (9 * C * u ^ 4) * (density ν (R z) * density ν (T z)) ≤ spinDeficit ν z := by
  have h := lattice_bubble_prod ν z S (fun i => l * leg ν z i) (fun i => u * leg ν z i)
    (fun i => mul_nonneg hl.le (leg_pos ν z i).le) (fun i => mul_nonneg hu.le (leg_pos ν z i).le)
    hlo hhi
  rw [prod_leg, prod_leg] at h
  have hn : 0 < (S.card : ℝ) := (pow_pos (Nat.cast_pos.mpr (R_pos z)) 3).trans_le hcard
  exact cancel_window hn hu hC (spinDeficit_nonneg ν z) (density_pos ν (R_pos z))
    (density_pos ν (T_pos z)) h (row_bound ν (R_pos z) hC hb hcard hdiam)

end IsingI.Shape
end
