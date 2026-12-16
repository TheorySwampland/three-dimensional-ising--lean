module

public import UniqueCFT.Analysis.Modular.Singular

/-! A weighted least-squares inequality on the Tomita graph. It supplies
an operator-norm bound even when the two graph coordinates are assigned
unequal weights. The comparison only uses commutation with the algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Singular

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {X B : E →L[ℂ] E} {R q : ℝ}

theorem cut_mem (hX : X ∈ M) (R : ℝ) : cut X R ∈ M :=
  mul_mem hX (cfc_mem (mul_mem (star_mem hX) hX) _)

private theorem inner_adj (A : E →L[ℂ] E) (x y : E) :
    ⟪A x, y⟫_ℂ = ⟪x, star A y⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right A x y).symm

theorem forward_energy (X : E →L[ℂ] E) (hR : 0 < R) (x : E) :
    ⟪cut X R x, (X * Q X R) x⟫_ℂ = ⟪U X R x, U X R x⟫_ℂ := by
  rw [inner_adj, inner_adj (U X R), U_symm, ← mul_apply_eq_comp,
    ← mul_apply_eq_comp, U_mul_U _ hR, cut, star_mul, P_symm, ← mul_assoc, mul_assoc _ (star X)]
  rfl

theorem backward_energy (X : E →L[ℂ] E) (hR : 0 < R) (x : E) :
    ⟪star (cut X R) x, star (X * Q X R) x⟫_ℂ =
      ⟪V X R (star X x), V X R (star X x)⟫_ℂ := by
  rw [cut, star_mul, star_mul, P_symm, Q_symm, mul_apply_eq_comp, mul_apply_eq_comp,
    inner_adj (P X R), P_symm, inner_adj (V X R), V_symm,
    ← mul_apply_eq_comp (P X R), ← mul_apply_eq_comp (V X R), V_mul_V _ hR]

theorem target_energy (hX : X ∈ M) (hB : B ∈ M.commutant) (hR : 0 < R) (x : E) :
    ⟪U X R x, B (V X R (star X x))⟫_ℂ =
      (R : ℂ) * ⟪(X * Q X R) x, B x⟫_ℂ := by
  have hV : V X R ∈ M := cfc_mem (mul_mem (star_mem hX) hX) _
  have he : B (V X R (star X x)) = V X R (star X (B x)) := by
    rw [← mul_apply_eq_comp, ← VonNeumannAlgebra.mem_commutant_iff.mp hB _ hV,
      mul_apply_eq_comp, ← mul_apply_eq_comp B,
      ← VonNeumannAlgebra.mem_commutant_iff.mp hB _ (star_mem hX), mul_apply_eq_comp]
  rw [he, inner_adj, U_symm, ← mul_apply_eq_comp, U_mul_V _ hR, smul_apply,
    ← Complex.coe_smul, inner_smul_right, inner_adj (X * Q X R), star_mul, Q_symm, mul_apply_eq_comp]

theorem bound_cross (hX : X ∈ M) (hB : B ∈ M.commutant)
    (hR : 0 < R) (_hq : 0 < q) (hr : ‖B‖ ≤ R * q) (x : E) :
    (⟪(X * Q X R) x, B x⟫_ℂ).re ≤ ‖U X R x‖^2 + q^2 * ‖V X R (star X x)‖^2 := by
  have he := congrArg Complex.re (target_energy hX hB hR x)
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at he
  apply (mul_le_mul_iff_of_pos_left hR).mp
  rw [← he]
  refine (re_inner_le_norm (𝕜 := ℂ) (U X R x) (B (V X R (star X x)))).trans ?_
  refine (mul_le_mul_of_nonneg_left (B.le_of_opNorm_le hr _) (norm_nonneg _)).trans ?_
  have hu := sq_nonneg (‖U X R x‖ - q * ‖V X R (star X x)‖)
  nlinarith [mul_nonneg hR.le hu, mul_nonneg hR.le (sq_nonneg ‖U X R x‖),
    mul_nonneg hR.le (sq_nonneg (q * ‖V X R (star X x)‖))]

/-- Squared residual including a positive weight on the adjoint. -/
def objective (q : ℝ) (B X : E →L[ℂ] E) (x : E) :=
  ‖X x - B x‖ ^ 2 + q^2 * ‖star X x‖ ^ 2

theorem truncate_objective (hX : X ∈ M) (hB : B ∈ M.commutant)
    (hR : 0 < R) (hq : 0 < q) (hr : ‖B‖ ≤ R * q) (x : E) :
    objective q B (cut X R) x ≤ objective q B X x := by
  let Y := X * Q X R
  have h₁ : (⟪cut X R x, Y x⟫_ℂ).re = ‖U X R x‖^2 := by
    rw [show Y = X * Q X R by rfl, forward_energy X hR, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    rfl
  have h₂ : (⟪star (cut X R) x, star Y x⟫_ℂ).re = ‖V X R (star X x)‖^2 := by
    rw [show Y = X * Q X R by rfl, backward_energy X hR, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    rfl
  have hb : (⟪B x, Y x⟫_ℂ).re ≤ ‖U X R x‖^2 + q^2 * ‖V X R (star X x)‖^2 := by
    rw [← inner_conj_symm (𝕜 := ℂ), Complex.conj_re]
    exact bound_cross hX hB hR hq hr x
  have he : X = cut X R + Y := by
    unfold cut Y
    rw [Q_eq _ hR, mul_sub, mul_one, add_sub_cancel]
  unfold objective
  conv_rhs => rw [he, add_apply, add_sub_right_comm, star_add, add_apply,
    norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), inner_sub_left]
  simp only [RCLike.re_to_complex, Complex.sub_re, h₁, h₂]
  linarith [sq_nonneg ‖Y x‖, mul_nonneg (sq_nonneg q) (sq_nonneg ‖star Y x‖)]

end UniqueCFT.Modular.Singular
end
