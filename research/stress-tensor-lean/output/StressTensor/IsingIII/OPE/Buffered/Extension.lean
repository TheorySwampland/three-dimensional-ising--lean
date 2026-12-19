module

public import UniqueCFT.Field.Spectrum.Gram

/-! Extend matrix elements from total subfamilies. Each represented row
is determined by its magnetic entries. The resulting identities on all
columns then determine every represented column. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE.Buffered

open UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace

variable {E α β ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {f : ι → E} {u v : E}

/-- Recover the left vector by testing against a total family on the right. -/
theorem vector_left_eq (hf : Wick.Total f)
    (h : ∀ k, ⟪u,f k⟫_ℂ = ⟪v,f k⟫_ℂ) : u = v := by
  apply ext_inner_right ℂ
  refine hf.induction (P := fun x => ⟪u,x⟫_ℂ = ⟪v,x⟫_ℂ)
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id))
    h (by simp) ?_ ?_
  · intro x y hx hy
    rw [inner_add_right, inner_add_right, hx, hy]
  · intro c x hx
    rw [inner_smul_right, inner_smul_right, hx]

/-- Recover the right vector by testing against a total family on the left. -/
theorem vector_right_eq (hf : Wick.Total f)
    (h : ∀ k, ⟪f k,u⟫_ℂ = ⟪f k,v⟫_ℂ) : u = v := by
  apply vector_left_eq hf
  intro k
  rw [← inner_conj_symm u, ← inner_conj_symm v, h]

/-- Only a representing vector for the given row is needed. The
operator acts on the right argument throughout. -/
theorem extend_row (R : β → E) (j : κ → β) (K : β → ℂ) (A : E →L[ℂ] E)
    (hr : Wick.Total (R ∘ j)) (hrow : ∃ w : E, ∀ y, K y = ⟪w,R y⟫_ℂ)
    (hmag : ∀ b, K (j b) = ⟪u,A (R (j b))⟫_ℂ) :
    ∀ y, K y = ⟪u,A (R y)⟫_ℂ := by
  obtain ⟨w,hw⟩ := hrow
  intro y
  rw [hw]
  refine hr.induction (P := fun z => ⟪w,z⟫_ℂ = ⟪u,A z⟫_ℂ)
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner A.continuous))
    (fun b => (hw _).symm.trans (hmag b)) (by simp) ?_ ?_ (R y)
  · intro x z hx hz
    rw [map_add, inner_add_right, inner_add_right, hx, hz]
  · intro c x hx
    rw [map_smul, inner_smul_right, inner_smul_right, hx]

/-- Extend a column whose values on the left are represented by a vector. -/
theorem extend_column (L : α → E) (i : ι → α) (K : α → ℂ)
    (hl : Wick.Total (L ∘ i)) (hcol : ∃ w : E, ∀ x, K x = ⟪L x,w⟫_ℂ)
    (hmag : ∀ a, K (i a) = ⟪L (i a),v⟫_ℂ) :
    ∀ x, K x = ⟪L x,v⟫_ℂ := by
  obtain ⟨w,hw⟩ := hcol
  have he : w = v := vector_right_eq hl fun a => (hw _).symm.trans (hmag a)
  subst w
  exact hw

/-- Recover all mixed matrix elements from the magnetic block. No
linearity, topology or density assumption is imposed on the index sets. -/
theorem extend_matrix (L : α → E) (R : β → E) (i : ι → α) (j : κ → β)
    (K : α → β → ℂ) (A : E →L[ℂ] E)
    (hl : Wick.Total (L ∘ i)) (hr : Wick.Total (R ∘ j))
    (hrow : ∀ a : ι, ∃ u : E, ∀ y, K (i a) y = ⟪u,R y⟫_ℂ)
    (hcol : ∀ y, ∃ v : E, ∀ x, K x y = ⟪L x,v⟫_ℂ)
    (hmag : ∀ a b, K (i a) (j b) = ⟪L (i a),A (R (j b))⟫_ℂ) :
    ∀ x y, K x y = ⟪L x,A (R y)⟫_ℂ := by
  intro x y
  exact extend_column L i (fun z => K z y) hl (hcol y)
    (fun a => extend_row R j (K (i a)) A hr (hrow a) (hmag a) y) x

/-- A bounded operator is determined by the matrix measured on two
possibly different total families. -/
theorem operator_eq {l : ι → E} {r : κ → E}
    (hl : Wick.Total l) (hr : Wick.Total r) {A B : E →L[ℂ] E}
    (h : ∀ a b, ⟪l a,A (r b)⟫_ℂ = ⟪l a,B (r b)⟫_ℂ) : A = B := by
  apply ContinuousLinearMap.ext
  refine hr.induction (P := fun x => A x = B x) (isClosed_eq A.continuous B.continuous)
    (fun b => vector_right_eq hl (fun a => h a b)) (by simp) ?_ ?_
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]
  · intro c x hx
    rw [map_smul, map_smul, hx]

end StressTensor.IsingIII.OPE.Buffered
