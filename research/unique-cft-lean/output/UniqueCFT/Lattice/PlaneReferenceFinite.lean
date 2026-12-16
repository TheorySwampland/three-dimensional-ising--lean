module

public import UniqueCFT.Entropy.StateProjection
public import UniqueCFT.Lattice.Strip.Window.PositiveLimit

/-! The reciprocal of the actual conditional likelihood replaces
prediction from the complete sampled exterior by prediction from the
ring. All projections are taken in the original coupling space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Likelihood

open Entropy Kosaki MeasureTheory

variable {ι : Type*} [DecidableEq ι] {ν : ProbabilityMeasure (ι → Bool)}
    {S E F : Finset ι}

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {Z : α → (ι → Bool)} (hZ : MeasurePreserving Z μ ν.toMeasure)

/-- A finite-volume conditional expectation identity expressed in L².
The reference and the complete exterior can have arbitrarily many sites. -/
theorem projection_inv_ratio (hp : Positive ν) (hd : Disjoint S (E ∪ F))
    {u : Lp ℝ 2 μ} (hu : u ∈ spinRecordSpace hZ (S ∪ E)) :
    ∃ v : Lp ℝ 2 μ, (v =ᵐ[μ] fun ω => (ratio ν S E F (Z ω))⁻¹ * u ω) ∧
      (spinRecordSpace hZ (E ∪ F)).starProjection v = (spinRecordSpace hZ E).starProjection u := by
  obtain ⟨G, hG⟩ := recordSpace_read _ u hu
  have hse := hd.mono_right Finset.subset_union_left
  let g (i : Pattern S) (e : Pattern E) := G ((split hse rfl).symm (i,e))
  let ring (d : Pattern (E ∪ F)) : Pattern E :=
    fun j => d ⟨j, Finset.mem_union_left F j.prop⟩
  let f (i : Pattern S) (d : Pattern (E ∪ F)) :=
    (weight (PinnedLaw ν (ring d)) i / weight (PinnedLaw ν d) i) * g i (ring d)
  let Y (ω : α) := (readPattern S (Z ω), readPattern (E ∪ F) (Z ω))
  have hY : Measurable Y :=
    ((measurable_readPattern _).comp hZ.measurable).prodMk
      ((measurable_readPattern _).comp hZ.measurable)
  let v := recordMap μ hY (Function.uncurry f)
  have hv : v =ᵐ[μ] fun ω => f (readPattern S (Z ω)) (readPattern (E ∪ F) (Z ω)) :=
    recordMap_ae μ hY (Function.uncurry f)
  have hu' : u =ᵐ[μ] fun ω => g (readPattern S (Z ω)) (readPattern E (Z ω)) := by
    filter_upwards [hG] with ω h
    rw [h]
    exact congrArg G ((split hse rfl).symm_apply_apply (readPattern (S ∪ E) (Z ω))).symm
  refine ⟨v, ?_, ?_⟩
  · filter_upwards [hu', hv] with ω h₁ h₂
    rw [h₁, h₂, ratio, inv_div, given_eq_pinned hp, given_eq_pinned hp]
    rfl
  rw [spin_projection hZ f hv, spin_projection hZ g hu']
  apply Lp.ext
  filter_upwards [recordMap_ae μ ((measurable_readPattern (E ∪ F)).comp hZ.measurable)
      (fun d => ∑ i, weight (PinnedLaw ν d) i * f i d),
    recordMap_ae μ ((measurable_readPattern E).comp hZ.measurable)
      (fun e => ∑ i, weight (PinnedLaw ν e) i * g i e)] with ω h₁ h₂
  rw [h₁, h₂]
  refine Finset.sum_congr rfl fun i _ => ?_
  let d := readPattern (E ∪ F) (Z ω)
  have hpos := hp ((split hd.symm rfl).symm (d,i))
  rw [weight_split] at hpos
  have hi := (pos_of_mul_pos_right hpos (weight_nonneg _ _)).ne'
  change weight (PinnedLaw ν d) i * ((weight (PinnedLaw ν (ring d)) i /
    weight (PinnedLaw ν d) i) * g i (ring d)) = _
  rw [← mul_assoc, mul_div_cancel₀ _ hi]
  rfl

end UniqueCFT.StripWindow.Likelihood
end
