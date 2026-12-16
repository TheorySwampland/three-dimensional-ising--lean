module

public import UniqueCFT.Lattice.Report.Null.Layer

/-! Each entry of an operator in the augmentation ideal at order
k+1 is determined by its input through order k. A fixed projection
selects a representative of these lower coefficients. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Truncation

open TensorProduct
open scoped Classical TensorProduct

variable {A E : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup E] [Module ℝ E] {B : Base A} {k : ℕ}

theorem lower_projection (B : Base A) (k : ℕ) :
    ∃ t : Module.End ℝ A,
      (∀ l : A →ₗ[ℝ] ℝ, B.annihilates k (l.comp t)) ∧
      ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (x : A ⊗[ℝ] E),
        x - t.rTensor E x ∈ B.layer _ k := by
  let U := (B.ideal ^ k).restrictScalars ℝ
  obtain ⟨V,hV⟩ := U.exists_isCompl
  let p := U.projection V hV
  refine ⟨LinearMap.id - p,?_,?_⟩
  · intro l c hc
    rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply]
    exact (congrArg l (sub_eq_zero.mpr (U.projection_apply_of_mem_left hV hc).symm)).trans
      (map_zero _)
  intro E _ _ x
  apply Base.mem_of_coefficients
  intro l hl
  rw [map_sub,coefficient_comp,sub_eq_zero]
  apply congrArg (fun r : A →ₗ[ℝ] ℝ => coefficient r x)
  apply LinearMap.ext
  intro c
  rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,map_sub,
    hl _ (U.projection_apply_mem hV c),sub_zero]

omit [FiniteDimensional ℝ A] in
theorem lower_entry {t : Module.End ℝ A}
    (ht : ∀ x : A ⊗[ℝ] E, x - t.rTensor E x ∈ B.layer _ k)
    {R : Module.End A (A ⊗[ℝ] E)} (hr : B.Small 1 R) {l : A →ₗ[ℝ] ℝ}
    (hl : B.annihilates (k+1) l) (x : A ⊗[ℝ] E) :
    coefficient l (R x) = coefficient l (R (t.rTensor E x)) := by
  rw [←sub_eq_zero,←map_sub,←map_sub]
  exact Base.coefficient_zero (hr.push (ht x)) hl

end UniqueCFT.Report.Null.Truncation
end
