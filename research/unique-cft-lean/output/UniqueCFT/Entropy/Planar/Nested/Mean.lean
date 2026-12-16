module

public import UniqueCFT.Entropy.Planar.Nested.Invariant

/-! Two disjoint resamplings share a weight. The corrected exterior
subspaces are the images of their original exterior subspaces under
one and the same bounded multiplier. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Correction

open MeasureTheory Filter
variable {α : Type*} {m n n' : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] [Fact (m ≤ m₀)]
    {q q' : α → ℝ} (c : Correction m n μ q) (d : Correction m n' μ q')

/-- A local change of weight with the same corrected exterior range. -/
def common : Op (Space m μ) := c.root.op * ((d.record.cond n).root.mono c.sub).op

omit [IsFiniteMeasure μ] in
theorem common_eq (h : q * μ[q'|n] =ᵐ[μ] q' * μ[q|n']) : c.common d = d.common c := by
  rw [common,common,RecordBound.op_mul,RecordBound.op_mul]
  apply RecordBound.op_congr
  filter_upwards [c.positive,d.positive,h] with ω hq hq' he
  have e := congrArg Real.sqrt he
  simp only [Pi.mul_apply,Real.sqrt_mul hq.le,Real.sqrt_mul hq'.le] at e
  exact e

omit [IsFiniteMeasure μ] in
theorem common_commute {f : α → ℝ} (hf : RecordBound μ m f) : Commute hf.op (c.common d) :=
  (hf.op_commute c.root).mul_right (hf.op_commute _)

theorem common_fixes {x : Space m μ} (hx : AEStronglyMeasurable[n] x.val μ) :
    c.op (c.common d x) = c.common d x := by
  apply c.fixes
  have h := (d.record.cond n).root
  exact ((Complex.continuous_ofReal.comp_aestronglyMeasurable h.measurable).mul hx).congr
    ((h.mono c.sub).op_ae x).symm

theorem common_range {x : Space m μ} (hx : c.op x = x) :
    ∃ y : Space m μ, AEStronglyMeasurable[n] y.val μ ∧ c.common d y = x := by
  let b := (d.record.cond n).root.mono c.sub
  obtain ⟨z,hz⟩ := d.mean_surjective c.sub (c.inverse.op x)
  have he : b.op (projection μ c.sub z) = projection μ c.sub (b.op z) :=
    congrArg (fun a : Op (Space m μ) => a z)
      (b.commutes_projection c.sub (d.record.cond n).root.measurable).eq
  refine ⟨projection μ c.sub z,projection_adapted μ c.sub _,?_⟩
  change c.root.op (b.op (projection μ c.sub z)) = x
  change b.op z = c.inverse.op x at hz
  rw [he,hz,(projection_fixed_iff μ c.sub _).mpr ((c.fixed_iff x).mp hx),c.root_inverse_apply]

end UniqueCFT.Entropy.Planar.Correction
end
