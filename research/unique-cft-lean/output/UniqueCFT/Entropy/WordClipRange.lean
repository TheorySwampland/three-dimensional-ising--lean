module

public import UniqueCFT.Entropy.WordCayley
public import UniqueCFT.Analysis.Modular.Truncation
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The bounded transform in a norm closure

Every contraction is twice the bounded transform of an element of the
same von Neumann algebra. Conversely the transform of an element of a
star algebra belongs to its norm closure. These facts allow a bounded
approximation to remain in the original algebra.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Double

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {D : StarSubalgebra ℂ (H →L[ℂ] H)} {a : H →L[ℂ] H}

theorem base_cfc (a : H →L[ℂ] H) :
    base a = cfc (fun s : ℝ => (1+s)⁻¹) (star a*a) := by
  let T := star a*a
  have ht : IsSelfAdjoint T := IsSelfAdjoint.star_mul_self _
  have hp (s : ℝ) (hs : s ∈ spectrum ℝ T) : 0 < 1+s :=
    add_pos_of_pos_of_nonneg one_pos (spectrum_nonneg_of_nonneg (star_mul_self_nonneg a) hs)
  have hc : ContinuousOn (fun s : ℝ => (1+s)⁻¹) (spectrum ℝ T) :=
    (continuousOn_const.add continuousOn_id).inv₀ fun s hs => (hp s hs).ne'
  have hm : (1+T) * cfc (fun s : ℝ => (1+s)⁻¹) T = 1 := by
    conv_lhs => lhs; rw [← cfc_id ℝ T ht, ← cfc_one ℝ T ht]
    rw [← cfc_add _ _ _ (by fun_prop) (by fun_prop), ← cfc_mul _ _ _ (by fun_prop) hc]
    refine (cfc_congr (g := (1 : ℝ → ℝ)) ?_).trans (cfc_one ℝ _ ht)
    exact fun s hs => mul_inv_cancel₀ (hp s hs).ne'
  apply ContinuousLinearMap.ext
  intro x
  apply solve
  have h := DFunLike.congr_fun hm x
  rw [mul_apply_eq_comp, add_apply, one_apply_eq_self, one_apply_eq_self] at h
  exact h

theorem clip_closure (ha : a ∈ D) : clip a ∈ D.topologicalClosure := by
  have hd := D.le_topologicalClosure ha
  have : IsClosed (D.topologicalClosure : Set (H →L[ℂ] H)) := D.isClosed_topologicalClosure
  rw [← mul_base, base_cfc]
  exact mul_mem hd (_root_.cfc_mem (𝕜' := ℂ) _ (mul_mem (star_mem hd) hd))

private def pre (t : ℝ) := (1 + Real.sqrt (1-t))⁻¹

private theorem pre_eq {t : ℝ} (ht : t ≤ 1) : 1 + pre t * t * pre t = pre t + pre t := by
  have hx : 0 < 1 + Real.sqrt (1-t) := by positivity
  unfold pre
  field_simp
  linarith only [Real.sq_sqrt (sub_nonneg.mpr ht)]

theorem twice_clip (ha : a ∈ M) (hn : ‖a‖ ≤ 1) :
    ∃ b ∈ M, clip b + clip b = a := by
  let T := star a*a
  let P := cfc pre T
  let b := a * P
  have ht : IsSelfAdjoint T := IsSelfAdjoint.star_mul_self _
  have hc : Continuous pre :=
    (continuous_const.add (continuous_const.sub continuous_id).sqrt).inv₀
      (fun x => (show 0 < 1 + Real.sqrt (1-x) by positivity).ne')
  have hp : P ∈ M := UniqueCFT.Modular.cfc_mem (mul_mem (star_mem ha) ha) _
  have hs : 1 + star b*b = P+P := by
    have he : star b*b = P*T*P := by
      have h : star P = P := (cfc_star pre T).symm
      rw [show b = a*P from rfl, star_mul, h, mul_assoc, ← mul_assoc (star a), ← mul_assoc]
    rw [he]
    unfold P
    conv_lhs => lhs; rw [← cfc_one ℝ T ht]
    conv_lhs => rhs; lhs; rhs; rw [← cfc_id ℝ T ht]
    rw [← cfc_mul _ _ _ hc.continuousOn (by fun_prop),
      ← cfc_mul _ _ _ (show Continuous (fun x => pre x * id x) from hc.mul continuous_id).continuousOn hc.continuousOn,
      ← cfc_add _ _ _ (by fun_prop) (show Continuous (fun x => pre x * id x * pre x) from (hc.mul continuous_id).mul hc).continuousOn,
      ← cfc_add _ _ _ hc.continuousOn hc.continuousOn]
    apply cfc_congr
    intro s hs
    apply pre_eq
    have hT : ‖T‖ ≤ 1 := by
      rw [show T = star a*a from rfl, CStarRing.norm_star_mul_self]
      exact (mul_le_mul hn hn (norm_nonneg a) zero_le_one).trans_eq (one_mul _)
    exact (le_abs_self s).trans ((Real.norm_eq_abs s).ge.trans
      ((spectrum.norm_le_norm_of_mem hs).trans hT))
  have he : (1+star b*b) * base b = 1 := by
    rw [add_mul, one_mul, mul_assoc, mul_base]
    exact eq_sub_iff_add_eq.mp (base_eq b)
  refine ⟨b, mul_mem ha hp, ?_⟩
  rw [← mul_base, ← add_mul, show b+b = a*(1+star b*b) by rw [hs,mul_add],
    mul_assoc, he, mul_one]

end UniqueCFT.Entropy.PulseWord.Algebra.Double
end
