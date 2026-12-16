module

public import UniqueCFT.Entropy.Planar.Corner
public import UniqueCFT.Entropy.Planar.Nested.Invariant

/-! In the reference coordinates of a window, every compressed
operator sends the constant vector to a vector on the ring. Indeed,
the projection onto corrected ring readings commutes with all the
elementary compressions. This argument works without any exterior
duality assumption. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Correction

open MeasureTheory Filter

variable {α : Type*} {m n v r : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [Fact (m ≤ m₀)] [IsFiniteMeasure μ] {q : α → ℝ}
    (c : Correction m n μ q) (hr : r ≤ n)

/-- Projection onto the corrected ring subspace. -/
def ringProjection : Op (Space m μ) :=
  c.root.op * projection μ (hr.trans c.sub) * c.inverse.op * c.op

theorem ringProjection_le : c.op * c.ringProjection hr = c.ringProjection hr := by
  apply ContinuousLinearMap.ext
  intro x
  exact c.fixes ((projection_adapted μ (hr.trans c.sub) _).mono hr)

theorem ringProjection_le' : c.ringProjection hr * c.op = c.ringProjection hr := by
  rw [ringProjection, mul_assoc, c.starProjection.isIdempotentElem.eq]

theorem ringProjection_reading {a : Op (Space m μ)} (ha : a ∈ readings m r μ) :
    Commute (c.ringProjection hr) a := by
  obtain ⟨_,hf,hrf,rfl⟩ := ha
  exact ((((hf.op_commute c.root).mul_right
    (hf.commutes_projection (hr.trans c.sub) hrf)).mul_right (hf.op_commute c.inverse)).mul_right
      (c.commutes_reading hf (hrf.mono hr))).symm

theorem ringProjection_compression (href : Reference μ v n r q)
    {a : Op (Space m μ)} (ha : a ∈ c.stage v) :
    Commute (c.ringProjection hr) (c.op * a * c.op) := by
  apply compressed_commute_of_generators c.starProjection readings_one
    readings_selfAdjoint readings_mul _ a ha
  rintro _ ⟨f,hf,hfv,rfl⟩
  rw [c.compress href hr hf hfv]
  exact (c.ringProjection_reading hr ⟨_, _, (hf.cond r).measurable, rfl⟩).mul_right
    ((c.ringProjection_le' hr).trans (c.ringProjection_le hr).symm)

theorem ringProjection_fixes {x : Space m μ} (hx : AEStronglyMeasurable[r] x.val μ) :
    c.ringProjection hr (c.root.op x) = c.root.op x := by
  change c.root.op (projection μ (hr.trans c.sub) (c.inverse.op
    (c.op (c.root.op x)))) = c.root.op x
  rw [c.fixes (hx.mono hr), c.inverse_root_apply, (projection_fixed_iff _ _ _).mpr hx]

omit [IsFiniteMeasure μ] in
theorem ringProjection_adapted (x : Space m μ) :
    AEStronglyMeasurable[r] (c.inverse.op (c.ringProjection hr x)).val μ := by
  change AEStronglyMeasurable[r] (c.inverse.op (c.root.op
    (projection μ (hr.trans c.sub) (c.inverse.op (c.op x))))).val μ
  rw [c.inverse_root_apply]
  exact projection_adapted μ _ _

include hr in
theorem entry_adapted (href : Reference μ v n r q)
    {a : Op (Space m μ)} (ha : a ∈ c.stage v) :
    AEStronglyMeasurable[r] (c.inverse.op ((c.op * a * c.op)
      (c.root.op (vacuum m μ)))).val μ := by
  let y := c.root.op (vacuum m μ)
  have h : c.ringProjection hr y = y :=
    c.ringProjection_fixes hr (aestronglyMeasurable_const.congr (vacuum_ae m μ).symm)
  have hfix := (DFunLike.congr_fun (c.ringProjection_compression hr href ha).eq y).trans
    (congrArg (c.op * a * c.op) h)
  exact hfix ▸ c.ringProjection_adapted hr ((c.op * a * c.op) y)

end UniqueCFT.Entropy.Planar.Correction
end
