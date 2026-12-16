module

public import UniqueCFT.Conformal.Domain.Conjugate
public import UniqueCFT.Conformal.Magnetic.Approximation
public import UniqueCFT.Field.Spectrum.Packet
import Mathlib.MeasureTheory.Function.L2Space

/-! Smear a bounded cutoff by real-time translation. The integral
is taken strongly on each vector. No norm continuity of the conjugate
operator family is assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Diamond.Domain GNS.Spectrum Filter MeasureTheory Geometry.Wedge
open scoped Topology InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U : OneParameterUnitaryGroup E) {f : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)

def timeCutoff (hf : Continuous f) (hc : HasCompactSupport f) (h : ℝ) (A : E →L[ℂ] E) :=
  (translated U h A 1 1).average hf hc

theorem timeCutoff_norm (h : ℝ) (A : E →L[ℂ] E) :
    ‖timeCutoff U hf hc h A‖ ≤ (∫ s : ℝ, |f s|) * ‖A‖ := by
  have hn : 0 ≤ ∫ s : ℝ, |f s| := integral_nonneg fun _ => abs_nonneg _
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hn (norm_nonneg _))
  intro x
  rw [timeCutoff, OperatorFamily.average_apply, mul_assoc, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono ((translated U h A 1 1).integrable hf hc x).norm
    ((hf.integrable_of_hasCompactSupport hc).abs.mul_const _)
  intro s
  simp only [translated, norm_smul, Real.norm_eq_abs, ContinuousLinearMap.comp_apply,
    one_apply_eq_self, norm_orbit]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (A.le_opNorm _).trans_eq (by rw [norm_orbit])

theorem timeCutoff_mem {M : VonNeumannAlgebra E} {h : ℝ} {A : E →L[ℂ] E}
    (hm : ∀ s ∈ tsupport f, (U.U (h*s)).comp (A.comp (U.U (-(h*s)))) ∈ M) :
    timeCutoff U hf hc h A ∈ M := by
  rw [← M.commutant_commutant]
  apply OperatorFamily.average_mem_commutant
  intro s hs
  rw [M.commutant_commutant]
  exact hm s hs

theorem timeCutoff_vacuum {Ω : E} (hv : ∀ t, U.U t Ω = Ω) (h : ℝ) (A : E →L[ℂ] E) :
    timeCutoff U hf hc h A Ω = window U f h (A Ω) := by
  refine (translated U h A 1 1).average_on_window hf hc (T := 1) (x := A Ω) ?_
  intro s _
  simp only [translated, ContinuousLinearMap.comp_apply, one_apply_eq_self, hv]

private theorem shift_adjoint (t : ℝ) (x y : E) :
    ⟪U.U t x, y⟫_ℂ = ⟪x, U.U (-t) y⟫_ℂ := by
  have hi : U.U t (U.U (-t) y) = y := by
    rw [← ContinuousLinearMap.comp_apply, ← U.add, add_neg_cancel, U.zero, one_apply_eq_self]
  rw [← inner_group U t x (U.U (-t) y), hi]

theorem timeCutoff_self (h : ℝ) {A : E →L[ℂ] E} (ha : IsSelfAdjoint A) :
    IsSelfAdjoint (timeCutoff U hf hc h A) := by
  let Y := translated U h A 1 1
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪Y.average hf hc x, y⟫_ℂ = ⟪x, Y.average hf hc y⟫_ℂ
  rw [OperatorFamily.average_apply, OperatorFamily.average_apply, ← inner_conj_symm,
    ← integral_inner (Y.integrable hf hc x), ← integral_conj,
    ← integral_inner (Y.integrable hf hc y)]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  have he : ⟪Y.op s x, y⟫_ℂ = ⟪x, Y.op s y⟫_ℂ := by
    simp only [Y, translated, ContinuousLinearMap.comp_apply, one_apply_eq_self]
    rw [shift_adjoint, (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ha).apply_clm,
      shift_adjoint, neg_neg]
  simp only [inner_conj_symm]
  simp only [← Complex.coe_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, he]

theorem timeCutoff_error {Ω : E} (hv : ∀ t, U.U t Ω = Ω) (h : ℝ) (A : E →L[ℂ] E) (v : E) :
    ‖timeCutoff U hf hc h A Ω - window U f h v‖ ≤
      (∫ s : ℝ, |f s|) * ‖A Ω - v‖ := by
  rw [timeCutoff_vacuum U hf hc hv]
  have he : window U f h (A Ω - v) = window U f h (A Ω) - window U f h v := by
    simp only [window, map_sub, smul_sub]
    exact integral_sub (integrable_window U hf hc h _) (integrable_window U hf hc h _)
  rw [← he]
  exact norm_window U f h _

theorem timeCutoff_rapid {Ω : E} (hv : ∀ t, U.U t Ω = Ω)
    {A : ℝ → E →L[ℂ] E} {v : ℝ → E}
    (ha : Stencil.Rapid (fun h => ‖A h Ω - v h‖)) :
    Stencil.Rapid (fun h => ‖timeCutoff U hf hc h (A h) Ω - window U f h (v h)‖) := by
  intro ε he
  have ht := (ha ε he).const_mul (∫ s : ℝ, |f s|)
  rw [mul_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    positivity
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [mul_left_comm (∫ s : ℝ, |f s|)]
  exact mul_le_mul_of_nonneg_left (timeCutoff_error U hf hc hv _ _ _) (by positivity)

end UniqueCFT.Magnetic
end
