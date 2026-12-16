module

public import UniqueCFT.Analysis.Rigidity.Contraction
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Local coordinates given by the center projection of the point
and the complementary projection of the one-step residual. The
linearized coordinate change is invertible by the compact Fredholm
alternative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Scaling Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →L[ℝ] E}

theorem center_of_fixed (S : Split A) {x : E} (hx : A x = x) : S.center x = x := by
  have hs : A (S.stable x) = S.stable x := (S.stable_comm x).symm.trans (by rw [hx])
  have hu : A (S.unstable x) = S.unstable x := (S.unstable_comm x).symm.trans (by rw [hx])
  have hp (y : E) (hy : A y = y) (n : ℕ) : (A^n) y = y := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,mul_apply_eq_comp,hy,ih]
  obtain ⟨n,h⟩ := S.contraction.exists
  obtain ⟨h₁,h₂⟩ := h x
  rw [hp _ hs] at h₁
  rw [hp _ hu] at h₂
  have h₃ : S.stable x = 0 := norm_le_zero_iff.mp (by linarith only [h₁])
  have h₄ : S.unstable x = 0 := norm_le_zero_iff.mp (by linarith only [h₂])
  simpa only [h₃,h₄,zero_add,add_zero] using S.sum x

theorem coordinate_unit [CompleteSpace E] (hA : IsCompactOperator A) (S : Split A) :
    IsUnit (1 - (A-S.center)) := by
  have hp : IsCompactOperator S.center := by
    have he : A ∘ S.center = S.center := funext S.fixed
    rw [← he]
    exact hA.comp_clm S.center
  have hc : IsCompactOperator (A-S.center) := hA.sub hp
  rcases hc.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1:ℝ) ≠ 0) with h|h
  · obtain ⟨x,hx⟩ := h.exists_hasEigenvector
    have h₁ : A x - S.center x = x := hx.apply_eq_smul.trans (one_smul _ _)
    have h₂ := congrArg S.center h₁
    rw [map_sub,S.center_id,S.center_comm,S.fixed,sub_self] at h₂
    rw [← h₂,sub_zero] at h₁
    exact (hx.2 ((center_of_fixed S h₁).symm.trans h₂.symm)).elim
  rw [spectrum.mem_resolventSet_iff,map_one] at h
  exact h

/-- The extension T needs a strict derivative only at the chosen
fixed state. No regularity of the extension on a whole open set is
used in changing coordinates. -/
structure Germ (T : E → E) (q : E) where
  A : E →L[ℝ] E
  split : Split A
  fixed : T q = q
  compact : IsCompactOperator A
  derivative : HasStrictFDerivAt T A q

namespace Germ

variable {T : E → E} {q : E} (M : Germ T q)

def change (y : E) := M.split.center (y-q) - ((T y-y) - M.split.center (T y-y))

theorem change_zero : M.change q = 0 := by
  simp only [change,M.fixed,sub_self,map_zero]

variable [CompleteSpace E]

def linear : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofUnit (coordinate_unit M.compact M.split).unit

theorem linear_apply (x : E) : M.linear x = x - (M.A x - M.split.center x) := rfl

theorem change_derivative : HasStrictFDerivAt M.change (M.linear : E →L[ℝ] E) q := by
  have h₁ := M.derivative.sub (hasStrictFDerivAt_id (𝕜 := ℝ) q)
  have h₂ := M.split.center.hasStrictFDerivAt.comp q h₁
  have h₃ := M.split.center.hasStrictFDerivAt.comp q
    (hasStrictFDerivAt_sub_const (𝕜 := ℝ) q)
  convert h₃.sub (h₁.sub h₂) using 1
  · rfl
  ext x
  change M.linear x = M.split.center x - ((M.A x-x) - M.split.center (M.A x-x))
  rw [linear_apply,map_sub,M.split.center_comm,M.split.fixed,sub_self]
  abel

def chart := M.change_derivative.localInverse M.change M.linear q

theorem chart_change : ∀ᶠ y in 𝓝 q, M.chart (M.change y) = y :=
  M.change_derivative.eventually_left_inverse

theorem change_chart : ∀ᶠ y in 𝓝 (0:E), M.change (M.chart y) = y :=
  M.change_zero ▸ M.change_derivative.eventually_right_inverse

theorem chart_zero : M.chart 0 = q := by
  simpa only [M.change_zero] using M.chart_change.self_of_nhds

theorem chart_derivative :
    HasStrictFDerivAt M.chart (M.linear.symm : E →L[ℝ] E) 0 := by
  simpa only [chart,M.change_zero] using M.change_derivative.to_localInverse

end Germ
end UniqueCFT.Rigidity
end
