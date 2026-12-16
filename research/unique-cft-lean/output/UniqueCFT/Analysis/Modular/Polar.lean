module

public import UniqueCFT.Analysis.Modular.Invariant
public import Mathlib.Analysis.Normed.Operator.Extend

/-! Polar decomposition of the bounded off-diagonal block. Its absolute
value has dense range since the transform has neither endpoint as an
eigenvalue. The isometric polar part is the modular conjugation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Complex ClosedSubmodule Filter
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : StandardSubspace E)

/-- Absolute value of the off-diagonal block. -/
def modulus : E →L[ℂ] E := cfc (fun s : ℝ => Real.sqrt (s * (1 - s))) (transform S)

theorem modulus_sq : modulus S * modulus S = transform S * (1 - transform S) := by
  have h := transform_selfAdjoint S
  have he : transform S * (1 - transform S) =
      cfc (fun s : ℝ => s * (1 - s)) (transform S) := by
    conv_lhs => rw [← cfc_id ℝ _ h, ← cfc_one ℝ _ h]
    rw [← cfc_sub _ _ _ (by fun_prop) (by fun_prop),
      ← cfc_mul _ _ _ (by fun_prop) (by fun_prop)]
    rfl
  rw [he, modulus, ← cfc_mul _ _ _ (by fun_prop) (by fun_prop)]
  apply cfc_congr
  intro s hs
  have hu := spectrum_transform S hs
  exact Real.mul_self_sqrt (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))

theorem modulus_flip (x : E) : modulus S (modulus S x) = flip S (flip S x) := by
  rw [← mul_apply_eq_comp, modulus_sq, mul_apply_eq_comp, sub_apply, one_apply_eq_self,
    map_sub, flip_flip]

theorem modulus_dense : DenseRange (modulus S) := by
  have h := smoothing_dense S
  rw [← modulus_sq] at h
  intro x
  refine closure_mono ?_ (h x)
  rintro _ ⟨y,rfl⟩
  exact ⟨modulus S y,rfl⟩

theorem flip_norm (x : E) : ‖flip S x‖ = ‖modulus S x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, flip_symm, ← modulus_flip]
  exact (cfc_real_symm S _ _ _).symm

theorem modulus_complement : modulus S.symplComp = modulus S := by
  have h := transform_selfAdjoint S
  have hc : cfc (fun s : ℝ => 1 - s) (transform S) = transform S.symplComp := by
    change cfc (fun s => (1 : ℝ → ℝ) s - id s) (transform S) = _
    rw [cfc_sub (1 : ℝ → ℝ) id, cfc_one ℝ _ h, cfc_id ℝ _ h, transform_one_sub]
  let g := fun s : ℝ => Real.sqrt (s * (1-s))
  unfold modulus
  rw [← hc, ← cfc_comp g _ _ h (by unfold g; fun_prop)]
  apply cfc_congr
  intro s _
  simp only [g, Function.comp_apply, sub_sub_cancel, mul_comm]

theorem flip_modulus (x : E) : flip S (modulus S x) = modulus S (flip S x) := by
  have he : flip S (modulus S x) = modulus S.symplComp (flip S x) :=
    intertwine_cfc (flip_transform S) (by fun_prop) x
  rwa [modulus_complement] at he

theorem modulus_transform (x : E) :
    modulus S (transform S x) = transform S (modulus S x) := by
  symm
  exact intertwine_cfc (B := (transform S).restrictScalars ℝ) (S := S) (T := S)
    (fun _ => rfl) (by fun_prop) x

/-- Conjugate linearity of the off-diagonal block. -/
def antiFlip : E →ₗ⋆[ℂ] E where
  toFun := flip S
  map_add' := map_add _
  map_smul' z x := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul, map_add, map_smul, map_smul,
      flip_I, ← Complex.coe_smul, ← Complex.coe_smul, ← mul_smul, ← add_smul]
    congr 1
    apply Complex.ext <;> simp

/-- Extend the isometry relating the two blocks over the dense range of
the modulus. -/
def polar : E →ₗᵢ⋆[ℂ] E :=
  (antiFlip S).extendOfIsometry (e := (modulus S).toLinearMap) (modulus_dense S) (flip_norm S)

theorem polar_modulus (x : E) : polar S (modulus S x) = flip S x :=
  LinearMap.extendOfIsometry_eq _ _ _ x

theorem polar_flip (x : E) : polar S (flip S x) = modulus S x := by
  refine (modulus_dense S).induction ?_
    (isClosed_eq ((polar S).continuous.comp (flip S).continuous) (modulus S).continuous) x
  rintro _ ⟨y,rfl⟩
  rw [flip_modulus, polar_modulus, modulus_flip]

theorem polar_twice (x : E) : polar S (polar S x) = x := by
  refine (modulus_dense S).induction ?_
    (isClosed_eq ((polar S).continuous.comp (polar S).continuous) continuous_id) x
  rintro _ ⟨y,rfl⟩
  rw [polar_modulus, polar_flip]

theorem polar_transform (x : E) :
    polar S (transform S x) = transform S.symplComp (polar S x) := by
  refine (modulus_dense S).induction ?_ (isClosed_eq
    ((polar S).continuous.comp (transform S).continuous)
    ((transform S.symplComp).continuous.comp (polar S).continuous)) x
  rintro _ ⟨y,rfl⟩
  rw [← modulus_transform, polar_modulus, polar_modulus, flip_transform]

/-- The antiunitary involution in the polar decomposition. -/
def conjugation : E ≃ₗᵢ⋆[ℂ] E where
  toLinearEquiv := {
    (polar S).toLinearMap with
    invFun := polar S
    left_inv := polar_twice S
    right_inv := polar_twice S }
  norm_map' := (polar S).norm_map

def polarReal : E →ₗᵢ[ℝ] E where
  toFun := polar S
  map_add' := map_add _
  map_smul' r x := by
    rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul]
    rfl
  norm_map' := (polar S).norm_map

theorem conjugation_inner (x y : E) :
    ⟪conjugation S x, conjugation S y⟫_ℂ = ⟪y, x⟫_ℂ := by
  have he (u v : E) : (⟪polar S u, polar S v⟫_ℂ).re = (⟪v, u⟫_ℂ).re :=
    ((polarReal S).inner_map_map u v).trans (real_inner_comm v u)
  apply Complex.ext
  · exact he x y
  · have hi := he x (I • y)
    rw [map_smulₛₗ, inner_smul_right, inner_smul_left, Complex.conj_I,
      neg_mul, neg_mul, Complex.neg_re, Complex.neg_re, Complex.I_mul_re,
      Complex.I_mul_re, neg_neg, neg_neg] at hi
    exact hi

end UniqueCFT.Modular
end
