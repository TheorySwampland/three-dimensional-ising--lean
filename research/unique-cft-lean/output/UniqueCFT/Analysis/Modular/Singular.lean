module

public import UniqueCFT.Analysis.Modular.Truncation

/-! A singular-value cutoff for a possibly non-self-adjoint operator.
Two auxiliary functions factor the error so that a weighted
Cauchy-Schwarz estimate applies in the presence of a commuting target. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Singular

open scoped InnerProductSpace

def gain (R s : ℝ) := R / max R (Real.sqrt s)
def gap (R s : ℝ) := 1 - gain R s
def small (R s : ℝ) := Real.sqrt (gain R s * gap R s)
def large (R s : ℝ) := max R (Real.sqrt s) * small R s

variable {R : ℝ}

theorem gain_pos (hR : 0 < R) (s : ℝ) : 0 < gain R s :=
  div_pos hR (lt_max_of_lt_left hR)

theorem gain_le (hR : 0 < R) (s : ℝ) : gain R s ≤ 1 :=
  (div_le_one (lt_max_of_lt_left hR)).mpr (le_max_left _ _)

theorem gain_continuous (hR : 0 < R) : Continuous (gain R) :=
  continuous_const.div (continuous_const.max Real.continuous_sqrt) fun _ =>
    (lt_max_of_lt_left hR).ne'

theorem gap_continuous (hR : 0 < R) : Continuous (gap R) :=
  continuous_const.sub (gain_continuous hR)

theorem small_continuous (hR : 0 < R) : Continuous (small R) :=
  ((gain_continuous hR).mul (gap_continuous hR)).sqrt

theorem large_continuous (hR : 0 < R) : Continuous (large R) :=
  (continuous_const.max Real.continuous_sqrt).mul (small_continuous hR)

theorem small_sq (hR : 0 < R) (s : ℝ) :
    small R s * small R s = gain R s * gap R s :=
  Real.mul_self_sqrt (mul_nonneg (gain_pos hR s).le (sub_nonneg.mpr (gain_le hR s)))

theorem large_small (hR : 0 < R) (s : ℝ) :
    large R s * small R s = R * gap R s := by
  rw [large, mul_assoc, small_sq hR, ← mul_assoc, gain, mul_div_cancel₀ _
    (lt_max_of_lt_left hR).ne']

theorem large_sq (hR : 0 < R) (s : ℝ) :
    large R s * large R s = gain R s * s * gap R s := by
  rcases le_total R (Real.sqrt s) with hs | hs
  · rw [large, max_eq_right hs, mul_mul_mul_comm, small_sq hR,
      Real.mul_self_sqrt (Real.sqrt_pos.mp (hR.trans_le hs)).le]
    ring
  · have hg : gap R s = 0 := by rw [gap, gain, max_eq_left hs, div_self hR.ne', sub_self]
    simp only [large, small, hg, mul_zero, Real.sqrt_zero]

theorem gain_sq_bound (hR : 0 < R) {s : ℝ} (hs : 0 ≤ s) :
    ‖gain R s * s * gain R s‖ ≤ R ^ 2 := by
  have he : gain R s * Real.sqrt s ≤ R := by
    unfold gain
    rw [div_mul_eq_mul_div, div_le_iff₀ (lt_max_of_lt_left hR)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (gain_pos hR s).le hs) (gain_pos hR s).le)]
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (mul_nonneg (gain_pos hR _).le
    (Real.sqrt_nonneg _)) he 2)
  rw [mul_pow, Real.sq_sqrt hs]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (X : E →L[ℂ] E)

def square := star X * X
def P (R : ℝ) := cfc (gain R) (square X)
def Q (R : ℝ) := cfc (gap R) (square X)
def U (R : ℝ) := cfc (large R) (square X)
def V (R : ℝ) := cfc (small R) (square X)
def cut (R : ℝ) := X * P X R

theorem P_symm (R : ℝ) : star (P X R) = P X R := (cfc_star _ _).symm
theorem Q_symm (R : ℝ) : star (Q X R) = Q X R := (cfc_star _ _).symm
theorem U_symm (R : ℝ) : star (U X R) = U X R := (cfc_star _ _).symm
theorem V_symm (R : ℝ) : star (V X R) = V X R := (cfc_star _ _).symm

theorem Q_eq (hR : 0 < R) : Q X R = 1 - P X R := by
  have h : IsSelfAdjoint (square X) := IsSelfAdjoint.star_mul_self _
  rw [P, Q, ← cfc_one ℝ _ h, ← cfc_sub _ _ _ (by fun_prop) (gain_continuous hR).continuousOn]
  rfl

theorem V_mul_V (hR : 0 < R) : V X R * V X R = P X R * Q X R := by
  rw [V, P, Q, ← cfc_mul _ _ _ (small_continuous hR).continuousOn
    (small_continuous hR).continuousOn, ← cfc_mul _ _ _ (gain_continuous hR).continuousOn
    (gap_continuous hR).continuousOn]
  exact cfc_congr fun s _ => small_sq hR s

theorem U_mul_U (hR : 0 < R) : U X R * U X R = P X R * square X * Q X R := by
  have h : IsSelfAdjoint (square X) := IsSelfAdjoint.star_mul_self _
  rw [U, P, Q]
  conv_rhs => lhs; rhs; rw [← cfc_id ℝ _ h]
  rw [← cfc_mul _ _ _ (large_continuous hR).continuousOn (large_continuous hR).continuousOn,
    ← cfc_mul _ _ _ (gain_continuous hR).continuousOn (by fun_prop),
    ← cfc_mul _ _ _ (show Continuous (fun x => gain R x * id x) from
      (gain_continuous hR).mul continuous_id).continuousOn
      (gap_continuous hR).continuousOn]
  exact cfc_congr fun s _ => large_sq hR s

theorem U_mul_V (hR : 0 < R) : U X R * V X R = R • Q X R := by
  rw [U, V, Q, ← cfc_mul _ _ _ (large_continuous hR).continuousOn
    (small_continuous hR).continuousOn, ← cfc_const_mul _ _ _ (gap_continuous hR).continuousOn]
  exact cfc_congr fun s _ => large_small hR s

theorem cut_bound (hR : 0 < R) : ‖cut X R‖ ≤ R := by
  have h : IsSelfAdjoint (square X) := IsSelfAdjoint.star_mul_self _
  rw [← sq_le_sq₀ (norm_nonneg _) hR.le, sq, ← CStarRing.norm_star_mul_self,
    cut, star_mul, P_symm, ← mul_assoc, mul_assoc (P X R) (star X)]
  change ‖P X R * square X * P X R‖ ≤ _
  rw [P]
  conv_lhs => arg 1; lhs; rhs; rw [← cfc_id ℝ _ h]
  rw [← cfc_mul _ _ _ (gain_continuous hR).continuousOn (by fun_prop),
    ← cfc_mul _ _ _ (show Continuous (fun x => gain R x * id x) from
      (gain_continuous hR).mul continuous_id).continuousOn
      (gain_continuous hR).continuousOn]
  exact norm_cfc_le (sq_nonneg _) fun s hs =>
    gain_sq_bound hR (spectrum_nonneg_of_nonneg (star_mul_self_nonneg X) hs)

end UniqueCFT.Modular.Singular
end
