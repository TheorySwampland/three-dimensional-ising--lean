module

public import NonGaussianQFT.Annulus.MassGeometry
import NonGaussianQFT.Sliding.Actual

/-! Mass of a translated tent against the critical correlation. The lower
bound uses the interior comparison. For an arbitrary displacement, split
the sum into a near box and an exterior controlled by the sliding estimate. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open Grid

/-- Every point of the translated tent has correlation at least a fixed
multiple of the susceptibility per unit volume at the tent radius. -/
theorem exists_sites_lower (ν : CriticalState) :
    ∃ A : ℝ, 0 < A ∧ ∀ (x : Site) (r : ℕ), 0 < r → ∀ w ∈ sites x r,
      boxSusceptibility ν r ≤ A * (r : ℝ)^3 * spinCorrelation ν (w - x) := by
  obtain ⟨K, hK, h⟩ :=
    ν.hasEnergyBound.exists_susceptibility_le_spinCorrelation ν.selectionMMS
  refine ⟨27 * K, by positivity, ?_⟩
  intro x r hr w hw
  have hsub : box r ⊆ box (3 * r) := fun y hy =>
    mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hy).trans (by omega))
  calc
    _ ≤ boxSusceptibility ν (3 * r) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => ν.spinCorrelation_nonneg y
    _ ≤ K * ((3 * r : ℕ) : ℝ)^3 * spinCorrelation ν (w - x) :=
      h _ (by omega) _ (mem_box_iff_latticeRadius_le.mpr (radius_sites hw).2)
    _ = _ := by push_cast; ring

/-- Each normalized tent sees a uniformly positive amount of correlation
from its anchor. -/
theorem exists_mass_lower (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Site) (r : ℕ), 0 < r →
      1 ≤ C * ∑ w ∈ sites x r, weight ν x r w * spinCorrelation ν (w - x) := by
  obtain ⟨A, hA, hA'⟩ := exists_sites_lower ν
  refine ⟨64 * A, by positivity, ?_⟩
  intro x r hr
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hχ := ν.boxSusceptibility_pos r
  calc
    _ = 64 * A * ((r : ℝ)^3 / 64 / boxSusceptibility ν r *
        (boxSusceptibility ν r / (A * (r : ℝ)^3))) := by field_simp
    _ ≤ 64 * A * ((∑ w ∈ sites x r, weight ν x r w) *
        (boxSusceptibility ν r / (A * (r : ℝ)^3))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (weight_sum_lower ν x r hr)
        (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_mul]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w hw =>
        mul_le_mul_of_nonneg_left ?_ (weight_nonneg _ _ _ _)) (by positivity)
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact hA' x r hr w hw

private theorem near_mass_le (ν : CriticalState) (S : Finset Site) (r : ℕ) (z : Site) :
    (∑ w ∈ S with w - z ∈ box r, spinCorrelation ν (w - z)) ≤ boxSusceptibility ν r := by
  let T := S.filter fun w => w - z ∈ box r
  have hinj : Set.InjOn (fun w => w - z) (T : Set Site) :=
    fun _ _ _ _ he => by simpa using he
  have hsub : T.image (fun w => w - z) ⊆ box r := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hw).2
  rw [← Finset.sum_image (f := spinCorrelation ν) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => ν.spinCorrelation_nonneg y

/-- The total correlation in a tent cube is controlled uniformly in the
location of the source, including sources inside the cube. -/
theorem exists_sites_mass_le (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Site) (r : ℕ), 0 < r → ∀ z : Site,
      (∑ w ∈ sites x r, spinCorrelation ν (w - z)) ≤ C * boxSusceptibility ν r := by
  obtain ⟨K, hK, hout⟩ :=
    ν.selectionMMS.exists_spinCorrelation_outer ν.selectionSlidingInfrared
  refine ⟨1 + 27 * K, by positivity, ?_⟩
  intro x r hr z
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hχ := ν.boxSusceptibility_pos r
  let T := (sites x r).filter fun w => w - z ∉ box r
  have hfar (w : Site) (hw : w ∈ T) :
      spinCorrelation ν (w - z) ≤ K * boxSusceptibility ν r / (r : ℝ)^3 := by
    have hrad : r ≤ latticeRadius (w - z) :=
      (lt_of_not_ge (mt mem_box_iff_latticeRadius_le.mpr (Finset.mem_filter.mp hw).2)).le
    apply (mul_le_mul_iff_right₀ hr').mp
    calc
      _ ≤ (latticeRadius (w - z) : ℝ) * spinCorrelation ν (w - z) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hrad) (ν.spinCorrelation_nonneg _)
      _ ≤ K * (boxSusceptibility ν r / (r : ℝ)^2) := hout r hr _ hrad
      _ = _ := by field_simp
  have hcard : (T.card : ℝ) ≤ 27 * (r : ℝ)^3 :=
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (sites_card_le x r hr)
  have hf : (∑ w ∈ T, spinCorrelation ν (w - z)) ≤ 27 * K * boxSusceptibility ν r := by
    calc
      _ ≤ ∑ _w ∈ T, K * boxSusceptibility ν r / (r : ℝ)^3 := Finset.sum_le_sum hfar
      _ = (T.card : ℝ) * (K * boxSusceptibility ν r / (r : ℝ)^3) := by simp
      _ ≤ 27 * (r : ℝ)^3 * (K * boxSusceptibility ν r / (r : ℝ)^3) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by field_simp
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun w => w - z ∈ box r)]
  exact (add_le_add (near_mass_le ν _ r z) hf).trans_eq (by ring)

/-- Uniform upper bound for the weighted visits from any anchor. -/
theorem exists_mass_upper (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Site) (r : ℕ), 0 < r → ∀ z : Site,
      (∑ w ∈ sites x r, weight ν x r w * spinCorrelation ν (w - z)) ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_sites_mass_le ν
  refine ⟨C, hC, ?_⟩
  intro x r hr z
  calc
    _ ≤ (boxSusceptibility ν r)⁻¹ * ∑ w ∈ sites x r, spinCorrelation ν (w - z) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_right (weight_le_inv ν x r w) (ν.spinCorrelation_nonneg _)
    _ ≤ _ := by
      rw [inv_mul_le_iff₀ (ν.boxSusceptibility_pos r), mul_comm]
      exact h x r hr z

/-- The full box of radius four times the shell scale carries at most a
constant times the susceptibility at the shell scale. -/
theorem exists_four_box_mass_le (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Site) (r : ℕ), 0 < r →
      (∑ w ∈ translate x (box (4*r)), spinCorrelation ν (w - x)) ≤
        C * boxSusceptibility ν r := by
  obtain ⟨K, hK, hIR⟩ := ν.selectionSlidingInfrared
  refine ⟨16 * K, by positivity, ?_⟩
  intro x r hr
  have hh := hIR (4 * r) r hr (by omega)
  simp only [translate, Finset.sum_map, Equiv.toEmbedding_apply, Equiv.coe_addRight,
    add_sub_cancel_right]
  change boxSusceptibility ν (4 * r) ≤ _
  rw [Nat.cast_mul, Nat.cast_ofNat] at hh
  field_simp at hh
  linarith only [hh]

/-- A distant two-point value is smaller than any value on the inner
translated tent by the ratio of the two length scales. -/
theorem exists_sites_outer_ratio (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Site) (r R : ℕ), 0 < r → r ≤ R → ∀ y ∈ sites x r,
      ∀ w : Site, R ≤ latticeRadius (w - x) →
        spinCorrelation ν (w - x) ≤ C * ((r : ℝ) / R) * spinCorrelation ν (y - x) := by
  obtain ⟨A, hA, hin⟩ := exists_sites_lower ν
  obtain ⟨K, hK, hout⟩ :=
    ν.selectionMMS.exists_spinCorrelation_outer ν.selectionSlidingInfrared
  refine ⟨K * A, by positivity, ?_⟩
  intro x r R hr hrR y hy w hw
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr (hr.trans_le hrR)
  apply (mul_le_mul_iff_right₀ hR').mp
  calc
    _ ≤ (latticeRadius (w - x) : ℝ) * spinCorrelation ν (w - x) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) (ν.spinCorrelation_nonneg _)
    _ ≤ K * (boxSusceptibility ν r / (r : ℝ)^2) := hout r hr _ (hrR.trans hw)
    _ ≤ K * ((A * (r : ℝ)^3 * spinCorrelation ν (y - x)) / (r : ℝ)^2) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (hin x r hr y hy) (sq_nonneg _)) hK.le
    _ = _ := by field_simp

private theorem spin_sub_comm (ν : CriticalState) (x y : Site) :
    spinCorrelation ν (x - y) = spinCorrelation ν (y - x) := by
  rw [← ν.correlate, ← ν.correlate]
  simp only [mul_comm]

/-- A visit to the outer shell and a connection back to an inner point cost
a factor of the ratio of radii. Only the ordering of the radii is needed. -/
theorem exists_mass_cross_of_le (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Site) (r R : ℕ), 0 < r → r ≤ R → ∀ y ∈ sites x r,
      (∑ w ∈ sites x R, weight ν x R w *
        (spinCorrelation ν (w - x) * spinCorrelation ν (y - w))) ≤
        C * ((r : ℝ) / R) * spinCorrelation ν (y - x) := by
  obtain ⟨A, hA, houter⟩ := exists_sites_outer_ratio ν
  obtain ⟨B, hB, hsum⟩ := exists_mass_upper ν
  refine ⟨A * B, by positivity, ?_⟩
  intro x r R hr hrR y hy
  let c := A * ((r : ℝ) / R) * spinCorrelation ν (y - x)
  have hc : 0 ≤ c := mul_nonneg (by positivity) (ν.spinCorrelation_nonneg _)
  calc
    _ ≤ c * ∑ w ∈ sites x R, weight ν x R w * spinCorrelation ν (w - y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w hw => ?_
      rw [spin_sub_comm ν y w, mul_left_comm c]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (houter x r R hr hrR y hy w (radius_sites hw).1) (ν.spinCorrelation_nonneg _))
        (weight_nonneg _ _ _ _)
    _ ≤ c * B := mul_le_mul_of_nonneg_left (hsum x R (hr.trans_le hrR) y) hc
    _ = _ := by unfold c; ring

theorem exists_mass_cross (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Site) (r R : ℕ), 0 < r → 8 * r ≤ R → ∀ y ∈ sites x r,
      (∑ w ∈ sites x R, weight ν x R w *
        (spinCorrelation ν (w - x) * spinCorrelation ν (y - w))) ≤
        C * ((r : ℝ) / R) * spinCorrelation ν (y - x) := by
  obtain ⟨C, hC, h⟩ := exists_mass_cross_of_le ν
  exact ⟨C, hC, fun x r R hr hR => h x r R hr (by omega)⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
