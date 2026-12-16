module

public import UniqueCFT.Entropy.Planar.Corner
public import UniqueCFT.Entropy.Planar.Total

/-! The update projection has full central support whenever the
window and the exterior together determine the plane record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter Set

variable {α : Type*} {m v n : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [Fact (m ≤ m₀)] [IsFiniteMeasure μ] {q : α → ℝ}

theorem indicator_vacuum {s : Set α} (hs : MeasurableSet[m] s) :
    ((RecordBound.indicator_one (μ := μ) hs).op (vacuum m μ)).val =ᵐ[μ]
      s.indicator (fun _ => (1 : ℂ)) := by
  filter_upwards [(RecordBound.indicator_one (μ := μ) hs).op_ae (vacuum m μ),
    vacuum_ae m μ] with ω h hω
  by_cases hs' : ω ∈ s <;> simp only [h, hω, indicator, hs', ↓reduceIte,
    Complex.ofReal_one, Complex.ofReal_zero, mul_one]

theorem indicator_product {s t : Set α} (hs : MeasurableSet[m] s) (ht : MeasurableSet[m] t) :
    ((RecordBound.indicator_one (μ := μ) hs).op
      ((RecordBound.indicator_one (μ := μ) ht).op (vacuum m μ))).val =ᵐ[μ]
      (s ∩ t).indicator (fun _ => (1 : ℂ)) := by
  filter_upwards [(RecordBound.indicator_one (μ := μ) hs).op_ae
    ((RecordBound.indicator_one (μ := μ) ht).op (vacuum m μ)), indicator_vacuum (μ := μ) ht]
    with ω h hω
  by_cases hs' : ω ∈ s <;> by_cases ht' : ω ∈ t <;> simp [h, hω, hs', ht']

namespace Correction

variable (h : Correction m n μ q)

theorem annihilator (hv : v ≤ m) (hj : lpMeas ℂ ℂ m 2 μ ≤ lpMeas ℂ ℂ (v ⊔ n) 2 μ)
    {T : Op (Space m μ)} (ht : ∀ y ∈ h.stage v, T * y * h.op = 0) : T = 0 := by
  have he : T * h.root.op = 0 := by
    refine operator_zero_of_intersections hv h.sub hj ?_
    intro s t hs ht'
    let f := RecordBound.indicator_one (μ := μ) (hv _ hs)
    let g := RecordBound.indicator_one (μ := μ) (h.sub _ ht')
    let z := g.op (vacuum m μ)
    have hz : AEStronglyMeasurable[n] z.val μ :=
      (stronglyMeasurable_const.indicator ht').aestronglyMeasurable.congr
        (indicator_vacuum (μ := μ) (h.sub _ ht')).symm
    have hy : f.op ∈ h.stage v := h.reading_mem
      ⟨_, f, (RecordBound.indicator_one (μ := μ) hs).measurable, rfl⟩
    refine ⟨f.op z, indicator_product (hv _ hs) (h.sub _ ht'), ?_⟩
    change T ((h.root.op * f.op) z) = 0
    rw [(h.root.op_commute f).eq]
    calc
      _ = (T * f.op * h.op) (h.root.op z) :=
        congrArg (fun y => T (f.op y)) (h.fixes hz).symm
      _ = 0 := by rw [ht f.op hy]; rfl
  calc
    T = T * (h.root.op * h.inverse.op) := by rw [h.root_inverse, mul_one]
    _ = 0 := by rw [← mul_assoc, he, zero_mul]

theorem full (hv : v ≤ m) (hj : lpMeas ℂ ℂ m 2 μ ≤ lpMeas ℂ ℂ (v ⊔ n) 2 μ) :
    FullCorner h.op (h.stage v) :=
  fun _ _ ht => h.annihilator hv hj ht

end Correction
end UniqueCFT.Entropy.Planar
end
