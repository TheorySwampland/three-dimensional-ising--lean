module

public import UniqueCFT.Entropy.Contact.SeamReference

/-! The quotient of two nested update corrections factors into a
reference-window function and an exterior function. The factors are
ordinary conditional means; no coordinates on a conditional fiber are
needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter Set

variable {α : Type*} {m V F H C E I G m₀ : MeasurableSpace α} {μ : Measure α}

/-- The large reference, exterior and ring are V, F, H. The smaller
update uses C, E, I. The remaining record G is the part of the large
window outside the smaller update. -/
structure NestedRecords (μ : Measure α) (m V F H C E I G : MeasurableSpace α) : Prop where
  window : V ≤ m
  exterior : E ≤ m
  inside : C ≤ V
  outer : F ≤ E
  gap : G ≤ E
  local_gap : G ≤ V
  ring : H ≤ G
  small_ring : I ≤ G
  whole : JointEvents μ m E C
  outside : JointEvents μ E F G

namespace NestedRecords

variable [IsFiniteMeasure μ] (h : NestedRecords μ m V F H C E I G)
    (hm : m ≤ m₀) {q p f : α → ℝ}
    (hq : RecordBound μ m q) (hp : RecordBound μ m p)
    (hr : Reference μ V F H q) (hs : Reference μ C E I p)

include h hm hq hp hr hs

/-- Compare the two corrected predictions of a reading of the smaller
window, keeping the extra local and exterior factors. -/
theorem compare (hf : RecordBound μ C f) :
    μ[f * μ[p | V] * q | E] =ᵐ[μ] μ[f * p * μ[q | E] | E] := by
  have hV := h.window.trans hm
  have hE := h.exterior.trans hm
  have hfp := ((hf.mono (h.inside.trans h.window)).mul hp).integrable hm
  have hr' := hr.smaller h.outside hV hE h.outer h.gap h.local_gap h.ring
    (hq.mono hm) ((hf.mono h.inside).mul (hp.cond V))
  have hh : μ[f * μ[p | V] | G] =ᵐ[μ] μ[f * p | E] := by
    have h₁ := condExp_mul_of_aestronglyMeasurable_left
      (hf.mono h.inside).measurable hfp (hp.integrable hm)
    have hs' : μ[f * p | E] =ᵐ[μ] μ[f | I] := hs _ hf.measurable hf.bound
    exact (condExp_congr_ae h₁.symm).trans ((condExp_condExp_of_le h.local_gap hV).trans
      ((condExp_condExp_of_le h.gap hE).symm.trans
        ((condExp_congr_ae hs').trans ((condExp_of_aestronglyMeasurable'
          (h.gap.trans hE) ((hf.cond I).mono h.small_ring).measurable integrable_condExp).trans
          hs'.symm))))
  have hi := (((hf.mono (h.inside.trans h.window)).mul hp).mul
    ((hq.cond E).mono h.exterior)).integrable hm
  refine hr'.trans (EventuallyEq.trans ?_
    (condExp_mul_of_aestronglyMeasurable_right (hq.cond E).measurable hi hfp).symm)
  filter_upwards [hh] with x hx
  simp only [Pi.mul_apply, hx]

/-- Here q is the correction for the large update and p for the small
one. Only the first conditional mean has to be implemented by a local
multiplication operator. -/
theorem factor : q * μ[p | V] =ᵐ[μ] p * μ[q | E] := by
  have hV := h.window.trans hm
  have hE := h.exterior.trans hm
  have hC := h.inside.trans hV
  refine h.whole.ae_eq hm hE hC (hq.mul ((hp.cond V).mono h.window))
    (hp.mul ((hq.cond E).mono h.exterior)) ?_
  intro s t ha hb
  let u := t.indicator (fun _ => (1 : ℝ))
  have hu : RecordBound μ C u := RecordBound.indicator_one hb
  have h₁ := (((hu.mono h.inside).mul (hp.cond V)).mono h.window).mul hq
  have h₂ := ((hu.mono (h.inside.trans h.window)).mul hp).mul ((hq.cond E).mono h.exterior)
  have he (f g : α → ℝ) : t.indicator (f * g) = u * g * f := by
    funext x
    by_cases hx : x ∈ t <;> simp [hx, u, mul_comm]
  rw [← setIntegral_indicator (hC _ hb), ← setIntegral_indicator (hC _ hb) (s := s)
      (f := p * μ[q | E]), he, he]
  have hh := h.compare hm hq hp hr hs hu
  have he' : u * μ[q | E] * p = u * p * μ[q | E] := mul_right_comm _ _ _
  rw [he', ← setIntegral_condExp hE (h₁.integrable hm) ha,
    ← setIntegral_condExp hE (h₂.integrable hm) ha]
  exact integral_congr_ae (ae_restrict_of_ae hh)

end NestedRecords
end UniqueCFT.Entropy.Planar
end
