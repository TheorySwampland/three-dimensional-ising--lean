module

public import UniqueCFT.Analysis.Semigroup.Differentiable
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.Normed.Operator.Mul

/-! Positive-time smoothness follows by keeping one positive factor
of the semigroup fixed in the formula for the derivative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.SymmetricSemigroup.Laws

open Set Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ → H →L[ℝ] H} (d : Laws T) {s t : ℝ}

include d

theorem deriv_add (hs : 0 < s) (ht : 0 < t) :
    deriv T (s+t) = deriv T s * T t := by
  have he : (fun y => T (y+t)) =ᶠ[𝓝 s] (fun y => T y * T t) := by
    filter_upwards [Ici_mem_nhds hs] with y hy
    exact d.add hy ht.le
  rw [← deriv_comp_add_const]
  exact (((d.differentiableAt hs).hasDerivAt.mul_const (T t)).congr_of_eventuallyEq he).deriv

theorem contDiffOn (n : ℕ) : ContDiffOn ℝ n T (Ioi 0) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ ht => (d.continuousAt ht).continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun _ ht => (d.differentiableAt ht).differentiableWithinAt,by simp,?_⟩
    intro t ht
    have hp := half_pos (show 0 < t from ht)
    have hq := half_lt_self (show 0 < t from ht)
    have he : deriv T =ᶠ[𝓝 t] (fun y => deriv T (t/2) * T (y-t/2)) := by
      filter_upwards [Ioi_mem_nhds hq] with y hy
      have he' := d.deriv_add hp (sub_pos.mpr hy)
      rwa [add_comm (t/2),sub_add_cancel] at he'
    have h₁ : ContDiffAt ℝ n (fun y => y-t/2) t := contDiffAt_id.sub contDiffAt_const
    have h₂ : ContDiffAt ℝ n (fun y => T (y-t/2)) t :=
      (ih.contDiffAt (Ioi_mem_nhds (sub_pos.mpr hq))).comp t h₁
    exact ((contDiffAt_const.mul h₂).congr_of_eventuallyEq he).contDiffWithinAt

end UniqueCFT.SymmetricSemigroup.Laws
end
