module

public import UniqueCFT.Entropy.Planar.Split.Scalar
public import UniqueCFT.Entropy.Planar.Split.SeedEntry

/-! The product density correction belongs to the outer stage. In
operator form it is the outer update compressed on both sides by the
two inner updates and the weight on their common exterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter

variable {α : Type*} {m n n' Z E v : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [Fact (m ≤ m₀)] [IsProbabilityMeasure μ] {p q r w : α → ℝ}
    (a : Correction m n μ q) (b : Correction m n' μ p) (c : Correction m Z μ r)
    (hZ : Z ≤ n) (hZ' : Z ≤ n')

private theorem pair_projection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A B C D W : Op H} (hA : IsStarProjection A) (hB : IsStarProjection B)
    (h : D = W * (A * B) * C * star (A * B) * W)
    (hab : Commute A B) (ha : Commute W A) (hb : Commute W B) :
    A * D = D ∧ B * D = D := by
  have he₁ : A * (W * (A * B)) = W * (A * B) := by
    rw [← mul_assoc, ha.symm.eq, mul_assoc, ← mul_assoc A, hA.isIdempotentElem.eq]
  have he₂ : B * (W * (A * B)) = W * (A * B) := by
    rw [← mul_assoc, hb.symm.eq, mul_assoc, ← mul_assoc B, hab.symm.eq, mul_assoc A,
      hB.isIdempotentElem.eq]
  rw [h]
  constructor
  · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, he₁]
  · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, he₂]

include hZ hZ'

private theorem seed_sandwich :
    (a.op*b.op) * c.op * star (a.op*b.op) =
      (seed_record a b c).op * projection μ c.sub * (seed_record a b c).op := by
  let X := a.op * b.op
  let S := (seed_record a b c).op
  let P := projection μ c.sub
  have hl : X * c.root.op * P = S * P := seed_op a b c hZ hZ'
  have hr : P * (c.root.op * star X) = P * S := seed_adjoint a b c hZ hZ'
  change X * (c.root.op * P * c.root.op) * star X = S * P * S
  rw [← mul_assoc, ← mul_assoc, hl, mul_assoc (S * P), mul_assoc S P, hr, mul_assoc]

theorem product_projection
    (hw : RecordBound μ m w) (hl : ∃ d : ℝ, 0 < d ∧ ∀ᵐ x ∂μ, d ≤ w x)
    (h : ∀ f : α → ℝ, RecordBound μ E f →
      μ[f * ((w * seed a b c) * (w * seed a b c)) | Z] =ᵐ[μ] fun _ => ∫ x, f x ∂μ) :
    ∃ (t : α → ℝ) (d : Correction m Z μ t), Reference μ E Z ⊥ t ∧
      d.op = hw.op * (a.op*b.op) * c.op * star (a.op*b.op) * hw.op := by
  let g := w * seed a b c
  have hg : RecordBound μ m g := hw.mul (seed_record a b c)
  have hp : ∃ l : ℝ, 0 < l ∧ ∀ᵐ ω ∂μ, l ≤ g ω := by
    obtain ⟨u,hu,hu'⟩ := hl
    obtain ⟨v,hv,hv'⟩ := seed_lower a b c
    refine ⟨u*v,mul_pos hu hv,?_⟩
    filter_upwards [hu',hv'] with ω h₁ h₂
    exact mul_le_mul h₁ h₂ hv.le (hu.le.trans h₁)
  have hr : Reference μ E Z ⊥ (g * g) := by
    intro f hf hb
    rw [condExp_bot]
    exact h f ⟨hf,hb⟩
  let d := Correction.of_product c.sub hg hp hr
  refine ⟨_,d,hr,?_⟩
  have hd : d.root.op = hw.op * (seed_record a b c).op :=
    (d.root_square_eq hg hp).trans (hw.op_mul _).symm
  have hd' := hd.trans (hw.op_commute _).eq
  change d.root.op * projection μ c.sub * d.root.op = _
  nth_rw 1 [hd]
  rw [hd']
  calc
    _ = hw.op * ((seed_record a b c).op * projection μ c.sub * (seed_record a b c).op) *
        hw.op := by simp only [mul_assoc]
    _ = _ := by rw [← seed_sandwich a b c hZ hZ']; simp only [mul_assoc]

theorem product_corner
    (hab : Commute a.op b.op) (ha : a.op ∈ c.stage v) (hb : b.op ∈ c.stage v)
    (hw : RecordBound μ m w) (hwa : AEStronglyMeasurable[n] w μ)
    (hwb : AEStronglyMeasurable[n'] w μ) (hwv : AEStronglyMeasurable[v] w μ)
    (hl : ∃ d : ℝ, 0 < d ∧ ∀ᵐ x ∂μ, d ≤ w x)
    (h : ∀ f : α → ℝ, RecordBound μ E f →
      μ[f * ((w * seed a b c) * (w * seed a b c)) | Z] =ᵐ[μ] fun _ => ∫ x, f x ∂μ) :
    ∃ (t : α → ℝ) (d : Correction m Z μ t), Reference μ E Z ⊥ t ∧
      a.op * d.op = d.op ∧ b.op * d.op = d.op ∧ d.op ∈ c.stage v := by
  obtain ⟨t,d,hr,he⟩ := product_projection a b c hZ hZ' hw hl h
  have hs := pair_projection a.starProjection b.starProjection he hab
    (a.commutes_reading hw hwa) (b.commutes_reading hw hwb)
  have hm : hw.op ∈ c.stage v := c.reading_mem ⟨_,hw,hwv,rfl⟩
  refine ⟨t,d,hr,hs.1,hs.2,?_⟩
  rw [he]
  exact mul_mem (mul_mem (mul_mem (mul_mem hm (mul_mem ha hb)) c.mem_stage)
    (star_mem (mul_mem ha hb))) hm

end UniqueCFT.Entropy.Planar
end
