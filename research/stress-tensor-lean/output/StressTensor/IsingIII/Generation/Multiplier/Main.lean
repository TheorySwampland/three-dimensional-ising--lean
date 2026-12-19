module

public import StressTensor.IsingIII.Generation.Multiplier.Power
public import StressTensor.IsingIII.Generation.Multiplier.Weight

/-! Joint bounded Borel functions of real plane readings commute with
a self-adjoint operator that preserves their multiplication graphs.
The resulting multiplier can be specified by any almost-everywhere
representative. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Multiplier

open MeasureTheory Filter UniqueCFT.Entropy.Planar

variable {α : Type*} {m : MeasurableSpace α} [m₀ : MeasurableSpace α] {μ : Measure α}
    [Fact (m ≤ m₀)] [IsFiniteMeasure μ] {P : Space m μ →L[ℂ] Space m μ}
    {q r s f : α → ℝ}

theorem borel {β : Type*} [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β]
    [MeasurableSpace β] [BorelSpace β] {u : α → β} {F : β → ℝ}
    (hp : IsSelfAdjoint P) (hu : AEStronglyMeasurable[record P hp] u μ)
    (hF : Measurable F) (hf : RecordBound μ m f) (he : f =ᵐ[μ] fun w => F (u w)) :
    Commute P hf.op := by
  apply commute_of_adapted hp hf
  exact ⟨F ∘ hu.mk u, (hF.comp hu.measurable_mk).stronglyMeasurable,
    he.trans (hu.ae_eq_mk.fun_comp F)⟩

theorem single (hp : IsSelfAdjoint P) (hq : AEStronglyMeasurable[m] q μ)
    (gq : Graph P q) {F : ℝ → ℝ} (hF : Measurable F)
    (hf : RecordBound μ m f) (he : f =ᵐ[μ] fun w => F (q w)) :
    Commute P hf.op :=
  borel hp (gq.adapted hp hq) hF hf he

theorem triple (hp : IsSelfAdjoint P) (hq : AEStronglyMeasurable[m] q μ)
    (hr : AEStronglyMeasurable[m] r μ) (hs : AEStronglyMeasurable[m] s μ)
    (gq : Graph P q) (gr : Graph P r) (gs : Graph P s) {F : ℝ × ℝ × ℝ → ℝ}
    (hF : Measurable F) (hf : RecordBound μ m f)
    (he : f =ᵐ[μ] fun w => F (q w, r w, s w)) : Commute P hf.op :=
  borel hp ((gq.adapted hp hq).prodMk ((gr.adapted hp hr).prodMk (gs.adapted hp hs)))
    hF hf he

/-- A single null set suffices for countably many input readings. -/
theorem family {ι : Type*} [Countable ι] {u : ι → α → ℝ} (hp : IsSelfAdjoint P)
    (hu : ∀ i, AEStronglyMeasurable[m] (u i) μ) (gu : ∀ i, Graph P (u i))
    {F : (ι → ℝ) → ℝ} (hF : Measurable F) (hf : RecordBound μ m f)
    (he : f =ᵐ[μ] fun w => F (fun i => u i w)) : Commute P hf.op := by
  have h (i : ι) := (gu i).adapted hp (hu i)
  let Q := fun w i => (h i).mk (u i) w
  have hm : Measurable[record P hp] Q := by
    let _ : MeasurableSpace α := record P hp
    exact measurable_pi_iff.mpr fun i => (h i).measurable_mk
  have hv : ∀ᵐ w ∂μ, ∀ i, u i w = Q w i := ae_all_iff.mpr fun i => (h i).ae_eq_mk
  refine commute_of_adapted hp hf ⟨F ∘ Q, (hF.comp hm).stronglyMeasurable, he.trans ?_⟩
  exact hv.mono fun _ hw => congrArg F (funext hw)

end StressTensor.IsingIII.Generation.Multiplier
end
