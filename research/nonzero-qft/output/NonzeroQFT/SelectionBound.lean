module

public import NonzeroQFT.SelectionInput
public import NonzeroQFT.SelectionMoment
public import NonzeroQFT.SelectionSymmetry
public import NonzeroQFT.SelectionSlab
public import NonzeroQFT.SelectionPlateau
public import NonzeroQFT.SelectionWitness

/-! A positive-time test receives a uniform contribution from the outer susceptibility shell. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom MeasureTheory Filter
open scoped BigOperators Topology

/-- The origin alone supplies a strictly positive contribution to susceptibility. -/
theorem boxSusceptibility_pos_of_nonneg {ν : CriticalState}
    (hG : ∀ h, 0 ≤ spinCorrelation ν h) (N : ℕ) : 0 < boxSusceptibility ν N := by
  apply lt_of_lt_of_le (show 0 < spinCorrelation ν 0 by simp)
  apply Finset.single_le_sum (fun x _ => hG x)
  simp [box, Fintype.mem_piFinset]

/-- A susceptibility ratio bounded strictly below one gives a fixed fraction of the
total susceptibility in the positive time slab. Each displacement there admits a
macroscopic set of base sites on the plateau of a single reflected test pair. -/
theorem exists_reflected_plateau_lower_bound_of_ratio (ν : CriticalState)
    (hG : ∀ h, 0 ≤ spinCorrelation ν h)
    (hcorrelate : ∀ x y, (∫ σ, spinValue σ x * spinValue σ y ∂ν.val.toMeasure) =
      spinCorrelation ν (y - x))
    (q : ℝ) (hq : q < 1) :
    ∃ (f : RealTest) (c : ℝ), HasCompactSupport (f : Point 2 → ℝ) ∧
      tsupport (f : Point 2 → ℝ) ⊆ {x | 0 < x 0} ∧ 0 < c ∧
      ∀ N : ℕ, 16 ≤ N → IsMagnetizationAtMesh (N : ℝ)⁻¹ →
        boxSusceptibility ν (N / 2) / boxSusceptibility ν N ≤ q →
        c * ((N : ℝ)⁻¹)^3 * boxSusceptibility ν N ≤
          ∫ σ, rawMagnetization (N : ℝ)⁻¹ σ (reflectTest f) *
            rawMagnetization (N : ℝ)⁻¹ σ f ∂ν.val.toMeasure := by
  obtain ⟨f, hfc, hft, hf0, b, hb, hgeometry⟩ := exists_selection_plateau
  have hq' : 0 < 1 - q := sub_pos.mpr hq
  refine ⟨f, b * (1 - q) / 6, hfc, hft, by positivity, ?_⟩
  intro N hn hm hrecord
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha : 0 < (N : ℝ)⁻¹ := inv_pos.mpr hN
  obtain ⟨A, hcard, hones⟩ := hgeometry N hn
  have hχ := boxSusceptibility_pos_of_nonneg hG N
  have hsum := box_sub_half_sum_le_six_mul_selectionSlab_sum N _ hG ν.spinCorrelation_swap ν.spinCorrelation_reflect
  change boxSusceptibility ν N - boxSusceptibility ν (N / 2) ≤ _ at hsum
  have hratio := (div_le_iff₀ hχ).mp hrecord
  have hslab : (1 - q) * boxSusceptibility ν N / 6 ≤
      ∑ h ∈ selectionSlab N, spinCorrelation ν h := by
    linarith only [hsum, hratio]
  have hplateau : (A.card : ℝ) * (∑ h ∈ selectionSlab N, spinCorrelation ν h) ≤
      ∑ h ∈ selectionSlab N, ∑ x ∈ A,
        reflectTest f (latticePoint (N : ℝ)⁻¹ x) *
        f (latticePoint (N : ℝ)⁻¹ (x + h)) * spinCorrelation ν h := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro h hh
    obtain ⟨hbox, hface⟩ := Finset.mem_filter.mp hh
    calc
      _ = ∑ _x ∈ A, spinCorrelation ν h := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro x hx
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (hones h hbox hface x hx) (hG h)
  have hwidth : (b * (N : ℝ)^3) * ((1 - q) * boxSusceptibility ν N / 6) ≤
      (A.card : ℝ) * (∑ h ∈ selectionSlab N, spinCorrelation ν h) :=
    mul_le_mul hcard hslab (by positivity [hχ]) (by positivity)
  have hraw := rawMagnetization_product_sum_le ha hm _ hcorrelate hG
    (reflectTest_compactSupport_disjoint hfc hft).1 hfc
    (fun x => by rw [reflectTest_apply]; exact hf0 _) hf0 A (selectionSlab N)
  calc
    _ = ((N : ℝ)⁻¹)^6 * ((b * (N : ℝ)^3) * ((1 - q) * boxSusceptibility ν N / 6)) := by
      field_simp [hN.ne']
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hwidth.trans hplateau) (by positivity)).trans hraw

/-- At a half-box record one positive time slab captures a twelfth of the total
susceptibility, uniformly in the mesh. -/
theorem exists_reflected_plateau_lower_bound (ν : CriticalState) (s : SelectionInput ν) :
    ∃ (f : RealTest) (c : ℝ), HasCompactSupport (f : Point 2 → ℝ) ∧
      tsupport (f : Point 2 → ℝ) ⊆ {x | 0 < x 0} ∧ 0 < c ∧
      ∀ N : ℕ, 16 ≤ N → IsMagnetizationAtMesh (N : ℝ)⁻¹ →
        boxSusceptibility ν (N / 2) / boxSusceptibility ν N ≤ 1 / 2 →
        c * ((N : ℝ)⁻¹)^3 * boxSusceptibility ν N ≤
          ∫ σ, rawMagnetization (N : ℝ)⁻¹ σ (reflectTest f) *
            rawMagnetization (N : ℝ)⁻¹ σ f ∂ν.val.toMeasure :=
  exists_reflected_plateau_lower_bound_of_ratio ν s.nonneg s.correlate (1 / 2) (by norm_num)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
