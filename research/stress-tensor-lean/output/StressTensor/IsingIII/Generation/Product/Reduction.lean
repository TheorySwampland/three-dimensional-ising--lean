module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Reduction of a symmetric relation by an orthogonal projection.
The dense sets below require only Hilbert space closure. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Product

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {P : E →L[ℂ] E} {B : E → E → Prop}

/-- If a dense set in the range has images in the range, every vector
in the kernel that belongs to the domain has its image in the kernel. -/
theorem image_kernel (hp : IsSelfAdjoint P) (hi : ∀ x, P (P x) = P x)
    (hs : ∀ ⦃a b x y⦄, B a b → B x y → ⟪b,x⟫_ℂ = ⟪a,y⟫_ℂ)
    (hd : ∀ x, P x = x → x ∈ closure {a | ∃ b, B a b ∧ P b = b})
    {x y : E} (h : B x y) (hx : P x = 0) : P y = 0 := by
  have hsP := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hp).apply_clm
  refine ext_inner_left ℂ fun a => ?_
  rw [← hsP, inner_zero_right]
  have hc : IsClosed {v : E | ⟪v,y⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  refine closure_minimal ?_ hc (hd (P a) (hi a))
  rintro v ⟨w, hw, he⟩
  change ⟪v,y⟫_ℂ = 0
  rw [← hs hw h, ← he, hsP, hx, inner_zero_right]

/-- The second dense set is supplied by heat regularization in the
kernel. If x and P x both belong to the domain, their images intertwine. -/
theorem reduction (hp : IsSelfAdjoint P) (hi : ∀ x, P (P x) = P x)
    (hs : ∀ ⦃a b x y⦄, B a b → B x y → ⟪b,x⟫_ℂ = ⟪a,y⟫_ℂ)
    (hd : ∀ x, P x = x → x ∈ closure {a | ∃ b, B a b ∧ P b = b})
    (hk : ∀ x, P x = 0 → x ∈ closure {a | P a = 0 ∧ ∃ b, B a b})
    {x y z : E} (h : B x y) (h' : B (P x) z) : P y = z := by
  have hsP := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hp).apply_clm
  refine ext_inner_left ℂ fun a => ?_
  rw [← hsP]
  have h₁ : ⟪P a,y⟫_ℂ = ⟪P a,z⟫_ℂ := by
    have hc : IsClosed {v : E | ⟪v,y⟫_ℂ = ⟪v,z⟫_ℂ} :=
      isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    refine closure_minimal ?_ hc (hd (P a) (hi a))
    rintro v ⟨w, hw, he⟩
    change ⟪v,y⟫_ℂ = ⟪v,z⟫_ℂ
    rw [← hs hw h, ← hs hw h', ← hsP, he]
  have h₂ : ⟪a - P a,z⟫_ℂ = 0 := by
    have hc : IsClosed {v : E | ⟪v,z⟫_ℂ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    refine closure_minimal ?_ hc (hk (a - P a) (by rw [map_sub, hi, sub_self]))
    rintro v ⟨hv, w, hw⟩
    change ⟪v,z⟫_ℂ = 0
    rw [← hs hw h', ← hsP, image_kernel hp hi hs hd hw hv, inner_zero_left]
  rw [inner_sub_left] at h₂
  exact h₁.trans (sub_eq_zero.mp h₂).symm

end StressTensor.IsingIII.Generation.Product
end
