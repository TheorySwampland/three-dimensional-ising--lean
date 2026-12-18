module

public import StressTensor.Affine.Edge.Plane
import NonGaussianQFT.Mirror.MMS
import NonGaussianQFT.Fourier.Energy
import NonGaussianQFT.Scale.Ratio

/-! Uniform two-dimensional summation along any coordinate plane. Each
dyadic annulus of radius r pays for at most O(r²) sites and one axial
comparison at r/2. Its contribution gains the power 2 − p > 0. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Edge

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius spinCorrelation axialCorrelation spinCorrelation_zero)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState
  (selectionMMS hasEnergyBound spinCorrelation_nonneg)
open UniqueCFT UniqueCFT.Overlap

variable {ν : CriticalState} {T : Finset Site} {d : Fin 3} {s A p : ℝ}

private theorem annulus (hs : 1 ≤ s)
    (hp : ∀ r : ℝ, 1 ≤ r → r ≤ s →
      (r / s) ^ p * axialCorrelation ν ⌊r⌋₊ ≤ A * axialCorrelation ν ⌊s⌋₊)
    {n : ℕ} (hn : 2 ≤ n) (hns : (n : ℝ) ≤ s) (o : Site) (ht : Planar d T)
    (hT : ∀ j ∈ T, n / 2 < latticeRadius (j - o) ∧ latticeRadius (j - o) ≤ n) :
    (∑ j ∈ T, spinCorrelation ν (j - o)) ≤
      (9 * A * (2 : ℝ)^p) * (n : ℝ)^(2 - p) *
        (s^p * axialCorrelation ν ⌊s⌋₊) := by
  have hs' := one_pos.trans_le hs
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hc := planar_card ht o (by omega : 1 ≤ n) (fun j hj => (hT j hj).2)
  have hub (j : Site) (hj : j ∈ T) :
      spinCorrelation ν (j-o) ≤ axialCorrelation ν ⌊(n : ℝ) / 2⌋₊ := by
    refine ((selectionMMS ν).upper _).trans ((selectionMMS ν).antitone (Nat.floor_le_of_le ?_))
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact_mod_cast (show n ≤ latticeRadius (j-o) * 2 by have := (hT j hj).1; omega)
  have hcmp := hp ((n:ℝ) / 2) (by linarith) (by linarith)
  have hpow : 0 < ((n:ℝ) / 2 / s)^p := by positivity
  have hax := le_div_iff₀' hpow |>.mpr hcmp
  have hz : 0 ≤ axialCorrelation ν ⌊(n : ℝ) / 2⌋₊ := spinCorrelation_nonneg ν _
  calc
    _ ≤ ∑ _j ∈ T, axialCorrelation ν ⌊(n : ℝ) / 2⌋₊ := Finset.sum_le_sum hub
    _ = (T.card : ℝ) * axialCorrelation ν ⌊(n : ℝ) / 2⌋₊ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 9 * (n:ℝ)^2 * (A * axialCorrelation ν ⌊s⌋₊ / ((n:ℝ) / 2 / s)^p) :=
      mul_le_mul hc hax hz (by positivity)
    _ = _ := by
      rw [Real.div_rpow (by positivity) hs'.le, Real.div_rpow hn0.le (by norm_num),
        Real.rpow_sub hn0, Real.rpow_two]
      have hj : 0 < (n:ℝ)^p := by positivity
      have hb : 0 < (2:ℝ)^p := by positivity
      have hu : 0 < s^p := by positivity
      field_simp

private theorem core (hs : 1 ≤ s)
    (hp : ∀ r : ℝ, 1 ≤ r → r ≤ s →
      (r / s) ^ p * axialCorrelation ν ⌊r⌋₊ ≤ A * axialCorrelation ν ⌊s⌋₊)
    (o : Site) (ht : Planar d T) (hT : ∀ j ∈ T, latticeRadius (j - o) ≤ 1) :
    (∑ j ∈ T, spinCorrelation ν (j-o)) ≤
      9 * A / axialCorrelation ν 1 * (s^p * axialCorrelation ν ⌊s⌋₊) := by
  have hq := (hasEnergyBound ν).axial_pos (selectionMMS ν) 1
  have hc : (T.card : ℝ) ≤ 9 := by simpa using planar_card ht o le_rfl hT
  have ht' (j : Site) : spinCorrelation ν (j - o) ≤ 1 := by
    refine ((selectionMMS ν).upper _).trans (((selectionMMS ν).antitone (Nat.zero_le _)).trans ?_)
    simp only [axialCorrelation, Nat.cast_zero, Pi.single_zero]
    exact (spinCorrelation_zero ν).le
  have hs' := one_pos.trans_le hs
  have hh := hp 1 le_rfl hs
  rw [Nat.floor_one, Real.div_rpow zero_le_one hs'.le, Real.one_rpow, one_div,
    inv_mul_le_iff₀ (by positivity : 0 < s^p)] at hh
  have hb : (∑ j ∈ T, spinCorrelation ν (j - o)) ≤ 9 := by
    have hu := Finset.sum_le_sum (s := T) (fun j _ => ht' j)
    exact hu.trans (by simpa using hc : (∑ _j ∈ T, (1:ℝ)) ≤ 9)
  refine hb.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hq]
  linarith only [hh]

/-- A bound uniform in the normal, plane, center and observation scale.
No lower bound on either side length of the observation is required. -/
theorem plane_row (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 ≤ s →
      ∀ (T : Finset Site) (d : Fin 3), Planar d T → ∀ o : Site,
      (∀ j ∈ T, (latticeRadius (j - o) : ℝ) ≤ s) →
      (∑ j ∈ T, spinCorrelation ν (j-o)) ≤ C * s ^ 2 * axialCorrelation ν ⌊s⌋₊ := by
  obtain ⟨p, A, _, hp, ha, hpow⟩ := TwoPoint.axial_lower_power ν
  have hp' : p < 2 := by linarith
  have hq := (hasEnergyBound ν).axial_pos (selectionMMS ν) 1
  obtain ⟨C, hc, hlo, hhi⟩ := summation p hp' (9 * A / axialCorrelation ν 1)
    (9 * A * (2:ℝ)^p) (by positivity)
  refine ⟨C, hc, ?_⟩
  intro s hs T d ht o hT
  have hs' := one_pos.trans_le hs
  have hv := axial_pos ν s
  let V := s ^ p * axialCorrelation ν ⌊s⌋₊
  have hV : 0 ≤ V := by unfold V; positivity
  have hcmp := fun r hr hrs => hpow r s hr hrs
  have hb (n : ℕ) (hn : 1 ≤ n) (hns : (n:ℝ) ≤ s) (U : Finset Site) (hu : Planar d U)
      (hr : ∀ j ∈ U, latticeRadius (j-o) ≤ n) :
      (∑ j ∈ U, spinCorrelation ν (j-o)) ≤ C * (n:ℝ)^(2-p) * V := by
    induction n using Nat.strong_induction_on generalizing U with
    | ind n ih =>
      rcases hn.eq_or_lt with rfl | hn'
      · rw [Nat.cast_one, Real.one_rpow, mul_one]
        exact (core hs hcmp o hu hr).trans (mul_le_mul_of_nonneg_right hlo hV)
      have hpos : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
      let inner := U.filter (fun j => latticeRadius (j-o) ≤ n/2)
      let outer := U.filter (fun j => ¬ latticeRadius (j-o) ≤ n/2)
      have hi : inner ⊆ U := Finset.filter_subset _ _
      have ho : outer ⊆ U := Finset.filter_subset _ _
      have hsmall := ih (n/2) (by omega) (by omega)
        ((Nat.cast_le.mpr (Nat.div_le_self n 2)).trans hns) inner (hu.subset hi)
        (fun _ hj => (Finset.mem_filter.mp hj).2)
      have hlarge := annulus hs hcmp (by omega : 2 ≤ n) hns o (hu.subset ho)
        (fun j hj => ⟨lt_of_not_ge (Finset.mem_filter.mp hj).2, hr j (ho hj)⟩)
      have hsum : (∑ j ∈ inner, spinCorrelation ν (j-o)) +
          (∑ j ∈ outer, spinCorrelation ν (j-o)) = ∑ j ∈ U, spinCorrelation ν (j-o) :=
        Finset.sum_filter_add_sum_filter_not _ _ _
      rw [← hsum, add_comm]
      refine (add_le_add hlarge (hsmall.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (halve (n := n) (sub_nonneg.mpr hp'.le)) hc.le) hV))).trans ?_
      calc
        _ = (9 * A * (2:ℝ)^p + C / (2:ℝ)^(2-p)) * (n:ℝ)^(2-p) * V := by
          unfold V
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hhi (by positivity)) hV
  refine (hb ⌊s⌋₊ (Nat.le_floor (by simpa using hs)) (Nat.floor_le hs'.le)
    T ht (fun j hj => Nat.le_floor (hT j hj))).trans ?_
  have hle := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hs'.le) (sub_nonneg.mpr hp'.le)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hc.le) hV).trans_eq ?_
  unfold V
  rw [← mul_assoc, mul_assoc C, ← Real.rpow_add hs', sub_add_cancel, Real.rpow_two]

end StressTensor.Affine.Edge
end
