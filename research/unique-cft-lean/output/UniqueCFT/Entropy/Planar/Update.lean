module

public import UniqueCFT.Entropy.Planar.Correction

/-! The plane update is the orthogonal projection onto all exterior
vectors times the square root of the reciprocal likelihood. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Correction

open MeasureTheory Filter

variable {α : Type*} {m n r : MeasurableSpace α} [m₀ : MeasurableSpace α] {μ : Measure α}
    [Fact (m ≤ m₀)] {q f : α → ℝ} (h : Correction m n μ q)

/-- The reference-law resampling projection on the original L² space. -/
def op : Space m μ →L[ℂ] Space m μ := h.root.op * projection μ h.sub * h.root.op

theorem op_apply (x : Space m μ) :
    h.op x = h.root.op (projection μ h.sub (h.root.op x)) := rfl

private theorem sandwich {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {a b : E →L[ℂ] E}
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) : IsSelfAdjoint (a * b * a) := by
  rw [IsSelfAdjoint, star_mul, star_mul, ha.star_eq, hb.star_eq, mul_assoc]

theorem selfAdjoint : IsSelfAdjoint h.op :=
  sandwich (E := Space m μ) (a := h.root.op) (b := projection μ h.sub)
    h.root.selfAdjoint (projection_star μ _)

variable [IsFiniteMeasure μ]

theorem fixes {x : Space m μ} (hx : AEStronglyMeasurable[n] x.val μ) :
    h.op (h.root.op x) = h.root.op x := by
  rw [h.op_apply, h.project_root_square hx]

theorem starProjection : IsStarProjection h.op := by
  refine ⟨?_, h.selfAdjoint⟩
  change h.op * h.op = h.op
  exact ContinuousLinearMap.ext fun x =>
    h.fixes (projection_adapted μ h.sub (h.root.op x))

theorem fixed_iff (x : Space m μ) :
    h.op x = x ↔ AEStronglyMeasurable[n] (h.inverse.op x).val μ := by
  constructor
  · intro hx
    have he : h.inverse.op x = projection μ h.sub (h.root.op x) := by
      calc
        _ = (h.inverse.op * h.root.op) (projection μ h.sub (h.root.op x)) :=
          congrArg h.inverse.op (hx.symm.trans (h.op_apply x))
        _ = _ := by rw [h.inverse_root]; rfl
    rw [he]
    exact projection_adapted μ h.sub (h.root.op x)
  · intro hx
    have ht : h.root.op (h.inverse.op x) = x := by
      change (h.root.op * h.inverse.op) x = _
      rw [h.root_inverse]
      rfl
    simpa only [ht] using h.fixes hx

theorem fixed (x : Space m μ) :
    h.op x = x ↔ AEStronglyMeasurable[n]
      (fun ω => (((Real.sqrt (q ω))⁻¹ : ℝ) : ℂ) * x.val ω) μ := by
  rw [h.fixed_iff]
  exact ⟨fun hx => hx.congr (h.inverse.op_ae x), fun hx => hx.congr (h.inverse.op_ae x).symm⟩

theorem commutes_reading (hf : RecordBound μ m f) (hn : AEStronglyMeasurable[n] f μ) :
    Commute hf.op h.op :=
  ((hf.op_commute h.root).mul_right (hf.commutes_projection h.sub hn)).mul_right
    (hf.op_commute h.root)

theorem commutes {T : Space m μ →L[ℂ] Space m μ} (hr : r ≤ n) (hx : T ∈ readings m r μ) :
    Commute T h.op := by
  obtain ⟨_, hf, hm, rfl⟩ := hx
  exact h.commutes_reading hf (hm.mono hr)

end UniqueCFT.Entropy.Planar.Correction
end
