module

public import UniqueCFT.Entropy.Planar.Split.Seed
public import UniqueCFT.Entropy.Planar.Split.Entry

/-! Compressed readings of the product of two updates.
The normalizing coefficient of the corrected exterior is a square.
Its conditional expectation against any bounded window reading is
measurable on the smaller reference ring. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter

variable {α : Type*} {m n n' Z F V : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [Fact (m ≤ m₀)] [IsFiniteMeasure μ] {q p r f : α → ℝ}
    (a : Correction m n μ q) (b : Correction m n' μ p) (c : Correction m Z μ r)
    (hZ : Z ≤ n) (hZ' : Z ≤ n')

private theorem adjoint_of_product {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {X R S P : Op H}
    (hr : IsSelfAdjoint R) (hs : IsSelfAdjoint S) (hp : IsSelfAdjoint P)
    (he : X * R * P = S * P) : P * (R * star X) = P * S := by
  simpa only [star_mul, hr.star_eq, hs.star_eq, hp.star_eq] using congrArg star he

include hZ hZ'

theorem seed_adjoint :
    projection μ c.sub * (c.root.op * star (a.op * b.op)) =
      projection μ c.sub * (seed_record a b c).op := by
  exact adjoint_of_product (X := a.op * b.op) c.root.selfAdjoint
    (seed_record a b c).selfAdjoint (projection_star μ c.sub) (seed_op a b c hZ hZ')

theorem seed_compression (hf : RecordBound μ m f) {x : Space m μ}
    (hx : AEStronglyMeasurable[Z] x.val μ) :
    c.inverse.op ((c.op * (star (a.op * b.op) * hf.op * (a.op * b.op)) * c.op)
      (c.root.op x)) =
    (((hf.mul ((seed_record a b c).mul (seed_record a b c))).cond Z).mono c.sub).op x := by
  let S := seed_record a b c
  let X := a.op * b.op
  let P := projection μ c.sub
  rw [mul_apply_eq_comp, c.fixes hx, mul_apply_eq_comp, c.op_apply, c.inverse_root_apply]
  change (P * (c.root.op * star X)) (hf.op (X (c.root.op x))) = _
  rw [show P * (c.root.op * star X) = P * S.op from seed_adjoint a b c hZ hZ',
    show X (c.root.op x) = S.op x from seed_apply a b c hZ hZ' hx]
  change P ((S.op * hf.op * S.op) x) = _
  rw [(S.op_commute hf).eq, mul_assoc, S.op_mul, hf.op_mul]
  exact RecordBound.project_product _ c.sub hx

theorem seed_adapted (hF : F ≤ Z) (hv : V ≤ m) (href : Reference μ V Z F r)
    (ha : a.op ∈ c.stage V) (hb : b.op ∈ c.stage V) (hf : RecordBound μ V f) :
    AEStronglyMeasurable[F] (μ[f * (seed a b c * seed a b c) | Z]) μ := by
  have hm : (hf.mono hv).op ∈ c.stage V :=
    c.reading_mem ⟨f, hf.mono hv, hf.measurable, rfl⟩
  have he := c.entry_adapted hF href
    (mul_mem (mul_mem (star_mem (mul_mem ha hb)) hm) (mul_mem ha hb))
  have hx : AEStronglyMeasurable[Z] (vacuum m μ).val μ :=
    aestronglyMeasurable_const.congr (vacuum_ae m μ).symm
  rw [seed_compression a b c hZ hZ' (hf.mono hv) hx] at he
  let S := seed_record a b c
  let W := (((hf.mono hv).mul (S.mul S)).cond Z).mono c.sub
  refine (Complex.continuous_re.comp_aestronglyMeasurable he).congr ?_
  filter_upwards [W.op_ae (vacuum m μ), vacuum_ae m μ] with ω h₁ h₂
  change ((W.op (vacuum m μ)).val ω).re = _
  rw [h₁, h₂, mul_one, Complex.ofReal_re]

end UniqueCFT.Entropy.Planar
end
