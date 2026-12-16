module

public import UniqueCFT.Conformal.Domain.Local
public import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-! Strong operator integrals of compactly supported scalar multiples.
Strong continuity of the integrand is enough. In particular no continuity
of the translated observable in operator norm is assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open MeasureTheory Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A strongly continuous family with a common pointwise operator bound. -/
structure OperatorFamily (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  op : ℝ → E →L[ℂ] E
  continuous : ∀ x, Continuous (fun s => op s x)
  bound : ℝ
  estimate : ∀ s x, ‖op s x‖ ≤ bound * ‖x‖

namespace OperatorFamily

variable (Y : OperatorFamily E) {f : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)

include hf hc in
omit [CompleteSpace E] in
theorem integrable (x : E) : Integrable (fun s => f s • Y.op s x) :=
  (hf.smul (Y.continuous x)).integrable_of_hasCompactSupport
    (hc.smul_right (f' := fun s => Y.op s x))

/-- The strong integral is a bounded operator by the uniform pointwise
estimate. -/
def average (hf : Continuous f) (hc : HasCompactSupport f) : E →L[ℂ] E :=
  LinearMap.mkContinuous ({
    toFun := fun x => ∫ s : ℝ, f s • Y.op s x
    map_add' := by
      intro x y
      simp only [map_add, smul_add]
      exact integral_add (Y.integrable hf hc x) (Y.integrable hf hc y)
    map_smul' := by
      intro a x
      simp only [map_smul, smul_comm _ a, RingHom.id_apply]
      exact integral_smul _ _ } : E →ₗ[ℂ] E)
    ((∫ s : ℝ, |f s|) * Y.bound) (by
      intro x
      change ‖∫ s : ℝ, f s • Y.op s x‖ ≤ _
      rw [mul_assoc, ← integral_mul_const]
      refine (norm_integral_le_integral_norm _).trans ?_
      apply integral_mono (Y.integrable hf hc x).norm
        ((hf.integrable_of_hasCompactSupport hc).abs.mul_const _)
      intro s
      change ‖f s • Y.op s x‖ ≤ |f s| * (Y.bound * ‖x‖)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (Y.estimate s x) (abs_nonneg _))

omit [CompleteSpace E] in
theorem average_apply (x : E) : Y.average hf hc x = ∫ s : ℝ, f s • Y.op s x := rfl

/-- Membership in a commutant survives strong averaging. Only the
operators on the support of the smearing must commute. -/
theorem average_mem_commutant {A : VonNeumannAlgebra E}
    (hY : ∀ s ∈ tsupport f, Y.op s ∈ A.commutant) :
    Y.average hf hc ∈ A.commutant := by
  rw [VonNeumannAlgebra.mem_commutant_iff]
  intro T hT
  ext x
  change T (Y.average hf hc x) = Y.average hf hc (T x)
  rw [average_apply, average_apply, ← T.integral_comp_comm (Y.integrable hf hc x)]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  change T (f s • Y.op s x) = f s • Y.op s (T x)
  by_cases hs : s ∈ tsupport f
  · have he : T (Y.op s x) = Y.op s (T x) :=
      DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp (hY s hs) T hT) x
    rw [← he]
    exact (T.restrictScalars ℝ).map_smul _ _
  · simp [image_eq_zero_of_notMem_tsupport hs]

theorem average_on_window {U : OneParameterUnitaryGroup E}
    {x Ω : E} {h : ℝ} {T : E →L[ℂ] E}
    (hY : ∀ s ∈ tsupport f, Y.op s Ω = T (U.U (h * s) x)) :
    Y.average hf hc Ω = T (window U f h x) := by
  rw [average_apply, window, ← T.integral_comp_comm (integrable_window U hf hc h x)]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  change f s • Y.op s Ω = T (f s • U.U (h * s) x)
  by_cases hs : s ∈ tsupport f
  · rw [hY s hs]
    exact ((T.restrictScalars ℝ).map_smul _ _).symm
  · simp [image_eq_zero_of_notMem_tsupport hs]

end OperatorFamily
end UniqueCFT.Diamond.Domain
end
