module

public import NonGaussianQFT.Scale.RatioShell
public import NonzeroQFT.SelectionInfrared
import NonzeroQFT.BalancedContactWitness

/-! Pointwise consequences of the susceptibility comparisons. The lower
bound uses a cube three times as large to accommodate the ℓ¹ distance. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.SelectionMMS

variable {ν : CriticalState} (m : SelectionMMS ν)
include m

/-- A uniform inverse-distance estimate on the exterior of any fixed cube,
expressed relative to its susceptibility. -/
theorem exists_spinCorrelation_outer (hIR : SelectionSlidingInfrared ν) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, 0 < R → ∀ x : Site, R ≤ latticeRadius x →
      (latticeRadius x : ℝ) * spinCorrelation ν x ≤ K * (boxSusceptibility ν R / (R : ℝ)^2) := by
  obtain ⟨A, hA, hIR⟩ := hIR
  refine ⟨27 * A, by positivity, ?_⟩
  intro R hR x hx
  have h := hR.trans_le hx
  have hr : 0 < (latticeRadius x : ℝ) := Nat.cast_pos.mpr h
  calc
    _ ≤ (latticeRadius x : ℝ) *
          (27 * boxSusceptibility ν (latticeRadius x) / (latticeRadius x : ℝ)^3) :=
      mul_le_mul_of_nonneg_left (m.radial_bound ν.spinCorrelation_nonneg x h) hr.le
    _ = 27 * (boxSusceptibility ν (latticeRadius x) / (latticeRadius x : ℝ)^2) := by field_simp
    _ ≤ 27 * (A * (boxSusceptibility ν R / (R : ℝ)^2)) :=
      mul_le_mul_of_nonneg_left (hIR _ _ hR hx) (by norm_num)
    _ = _ := by ring

/-- The MMS mean bound restricted to the axis. -/
theorem axial_cube_le (R : ℕ) (hR : 0 < R) :
    (R : ℝ)^3 * axialCorrelation ν R ≤ 27 * boxSusceptibility ν R := by
  let x : Site := Pi.single 0 (R : ℤ)
  have hr : latticeRadius x = R := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      by_cases hi : i = 0 <;> simp [x, hi]
    · simpa [x, latticeRadius] using Finset.le_sup
        (f := fun i => (x i).natAbs) (Finset.mem_univ (0 : Fin 3))
  have hh := m.radial_bound ν.spinCorrelation_nonneg x (hr.symm ▸ hR)
  rw [hr, le_div_iff₀ (by positivity), mul_comm] at hh
  exact hh

variable (hax : ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, 0 < R →
  boxSusceptibility ν R ≤ K * (R : ℝ)^3 * axialCorrelation ν R)
include hax

/-- Every point of the cube has correlation bounded below by a fixed
positive multiple of the average on the cube. -/
theorem exists_susceptibility_le_spinCorrelation_of_axial :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, 0 < R → ∀ x ∈ box R,
      boxSusceptibility ν R ≤ K * (R : ℝ)^3 * spinCorrelation ν x := by
  obtain ⟨A, hA, hax⟩ := hax
  refine ⟨27 * A, by positivity, ?_⟩
  intro R hR x hx
  have hx' : (∑ i, (x i).natAbs) ≤ 3 * R := by
    calc
      _ ≤ ∑ _i : Fin 3, R := Finset.sum_le_sum fun i hi =>
        (Finset.le_sup (f := fun j => (x j).natAbs) hi).trans (mem_box_iff_latticeRadius_le.mp hx)
      _ = _ := by simp
  have hsub : box R ⊆ box (3 * R) := fun y hy =>
    mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hy).trans (by omega))
  calc
    _ ≤ boxSusceptibility ν (3 * R) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => ν.spinCorrelation_nonneg y
    _ ≤ A * ((3 * R : ℕ) : ℝ)^3 * axialCorrelation ν (3 * R) := hax _ (by omega)
    _ ≤ A * ((3 * R : ℕ) : ℝ)^3 * spinCorrelation ν x :=
      mul_le_mul_of_nonneg_left ((m.antitone hx').trans (m.lower x)) (by positivity)
    _ = _ := by push_cast; ring

/-- Strict positivity follows from the uniform lower bound on the cube
containing the displacement. -/
theorem spinCorrelation_pos_of_axial (x : Site) : 0 < spinCorrelation ν x := by
  obtain ⟨K, hK, h⟩ := m.exists_susceptibility_le_spinCorrelation_of_axial hax
  let R := latticeRadius x + 1
  have hR : 0 < R := Nat.succ_pos _
  have hm := h R hR x (mem_box_iff_latticeRadius_le.mpr (Nat.le_succ _))
  exact pos_of_mul_pos_right ((ν.boxSusceptibility_pos _).trans_le hm) (by positivity)

/-- Transfer a susceptibility comparison of degree `n` to an axial comparison
of the complementary degree `p = 3 - n`. -/
private theorem exists_axial_scaled (n p : ℕ) (hp : n + p = 3)
    (P : ℕ → ℕ → Prop)
    (hratio : ∃ K : ℝ, 0 < K ∧ ∀ a b : ℕ, 0 < a → 0 < b → P a b →
      boxSusceptibility ν a / (a : ℝ)^n ≤ K * (boxSusceptibility ν b / (b : ℝ)^n)) :
    ∃ K : ℝ, 0 < K ∧ ∀ a b : ℕ, 0 < a → 0 < b → P a b →
      (a : ℝ)^p * axialCorrelation ν a ≤ K * ((b : ℝ)^p * axialCorrelation ν b) := by
  obtain ⟨A, hA, hax⟩ := hax
  obtain ⟨B, hB, hratio⟩ := hratio
  have he (r : ℕ) (hr : 0 < r) : (r : ℝ)^p * axialCorrelation ν r =
      (r : ℝ)^3 * axialCorrelation ν r / (r : ℝ)^n := by
    rw [← hp, pow_add]
    field_simp
  refine ⟨27 * B * A, by positivity, ?_⟩
  intro a b ha hb hab
  rw [he a ha, he b hb]
  calc
    _ ≤ 27 * boxSusceptibility ν a / (a : ℝ)^n :=
      div_le_div_of_nonneg_right (m.axial_cube_le a ha) (by positivity)
    _ = 27 * (boxSusceptibility ν a / (a : ℝ)^n) := by ring
    _ ≤ 27 * (B * (boxSusceptibility ν b / (b : ℝ)^n)) :=
      mul_le_mul_of_nonneg_left (hratio a b ha hb hab) (by norm_num)
    _ ≤ 27 * (B * (A * (b : ℝ)^3 * axialCorrelation ν b / (b : ℝ)^n)) := by
      gcongr
      exact hax b hb
    _ = _ := by ring

theorem exists_axial_upper_of_axial (hIR : SelectionSlidingInfrared ν) :
    ∃ K : ℝ, 0 < K ∧ ∀ r t : ℕ, 0 < r → r ≤ t →
      (t : ℝ) * axialCorrelation ν t ≤ K * ((r : ℝ) * axialCorrelation ν r) := by
  obtain ⟨B, hB, hIR⟩ := hIR
  obtain ⟨K, hK, h⟩ := m.exists_axial_scaled hax 2 1 rfl (fun t r => r ≤ t)
    ⟨B, hB, fun t r _ hr ht => hIR t r hr ht⟩
  exact ⟨K, hK, fun r t hr ht => by simpa using h t r (hr.trans_le ht) hr ht⟩

theorem exists_axial_lower_of_ratio
    (hratio : ∃ K : ℝ, 0 < K ∧ ∀ t R : ℕ, 0 < t → t ≤ R →
      boxSusceptibility ν t / (t : ℝ) ≤ K * (boxSusceptibility ν R / (R : ℝ))) :
    ∃ K : ℝ, 0 < K ∧ ∀ r t : ℕ, 0 < r → r ≤ t →
      (r : ℝ)^2 * axialCorrelation ν r ≤ K * ((t : ℝ)^2 * axialCorrelation ν t) := by
  obtain ⟨B, hB, hratio⟩ := hratio
  obtain ⟨K, hK, h⟩ := m.exists_axial_scaled hax 1 2 rfl (· ≤ ·)
    ⟨B, hB, fun r t hr _ ht => by simpa using hratio r t hr ht⟩
  exact ⟨K, hK, fun r t hr ht => h r t hr (hr.trans_le ht) ht⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit.SelectionMMS
