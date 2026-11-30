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

/-- A half-box record gives at least a twelfth of the total susceptibility in the
positive time slab. Every displacement there admits a macroscopic set of base sites
on the plateau of a single reflected test pair. -/
theorem exists_reflected_plateau_lower_bound (ν : CriticalState) (s : SelectionInput ν) :
    ∃ (f : RealTest) (c : ℝ), HasCompactSupport (f : Point 2 → ℝ) ∧
      tsupport (f : Point 2 → ℝ) ⊆ {x | 0 < x 0} ∧ 0 < c ∧
      ∀ N : ℕ, 16 ≤ N → IsMagnetizationAtMesh (N : ℝ)⁻¹ →
        boxSusceptibility ν (N / 2) / boxSusceptibility ν N ≤ 1 / 2 →
        c * ((N : ℝ)⁻¹)^3 * boxSusceptibility ν N ≤
          ∫ σ, rawMagnetization (N : ℝ)⁻¹ σ (reflectTest f) *
            rawMagnetization (N : ℝ)⁻¹ σ f ∂ν.val.toMeasure := by
  obtain ⟨f, hfc, hft, hf0, b, hb, hgeometry⟩ := exists_selection_plateau
  refine ⟨f, b / 12, hfc, hft, by positivity, ?_⟩
  intro N hn hm hrecord
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha : 0 < (N : ℝ)⁻¹ := inv_pos.mpr hN
  obtain ⟨A, hcard, hones⟩ := hgeometry N hn
  have hsum := box_sub_half_sum_le_six_mul_selectionSlab_sum N _ s.nonneg ν.spinCorrelation_swap ν.spinCorrelation_reflect
  change boxSusceptibility ν N - boxSusceptibility ν (N / 2) ≤ _ at hsum
  have hhalf := (div_le_iff₀ (s.susceptibility_pos N)).mp hrecord
  have hslab : boxSusceptibility ν N / 12 ≤ ∑ h ∈ selectionSlab N, spinCorrelation ν h := by
    linarith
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
          mul_le_mul_of_nonneg_right (hones h hbox hface x hx) (s.nonneg h)
  have hwidth : (b * (N : ℝ)^3) * (boxSusceptibility ν N / 12) ≤
      (A.card : ℝ) * (∑ h ∈ selectionSlab N, spinCorrelation ν h) :=
    mul_le_mul hcard hslab (by positivity [s.susceptibility_pos N]) (by positivity)
  have hraw := rawMagnetization_product_sum_le ha hm _ s.correlate s.nonneg
    (reflectTest_compactSupport_disjoint hfc hft).1 hfc
    (fun x => by rw [reflectTest_apply]; exact hf0 _) hf0 A (selectionSlab N)
  calc
    _ = ((N : ℝ)⁻¹)^6 * ((b * (N : ℝ)^3) * (boxSusceptibility ν N / 12)) := by
      field_simp [hN.ne']
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hwidth.trans hplateau) (by positivity)).trans hraw

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
