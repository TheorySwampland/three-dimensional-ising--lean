module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A positive lower bound for a squared product controls the logarithm
of every factor. No separate nonvanishing hypothesis is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.LogBound

open Finset Set

private theorem factor {a b u A B : ℝ} (ha : |a| ≤ A) (hb : b ≤ B)
    (hu : 0 < u) (he : u ≤ a^2*b) :
    |Real.log a| ≤ (|Real.log A| + |Real.log B| + 1)*(1+|Real.log u|) := by
  have hl := he.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg a))
  have ha₀ : a ≠ 0 := by
    rintro rfl
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul] at hl
    exact hu.not_ge hl
  have hb₀ : 0 < B := pos_of_mul_pos_right (hu.trans_le hl) (sq_nonneg _)
  have hlog := Real.log_le_log hu hl
  rw [Real.log_mul (pow_ne_zero _ ha₀) hb₀.ne',Real.log_pow,Nat.cast_ofNat] at hlog
  have hup := Real.log_le_log (abs_pos.mpr ha₀) ha
  rw [Real.log_abs] at hup
  refine (abs_le.mpr (show -(|Real.log A| + |Real.log B| + |Real.log u|) ≤ Real.log a ∧
    Real.log a ≤ |Real.log A| + |Real.log B| + |Real.log u| from ?_)).trans ?_
  · constructor
    · linarith only [hlog,neg_le_abs (Real.log u),le_abs_self (Real.log B),
        abs_nonneg (Real.log A),abs_nonneg (Real.log B),abs_nonneg (Real.log u)]
    linarith only [hup,le_abs_self (Real.log A),abs_nonneg (Real.log B),abs_nonneg (Real.log u)]
  linarith only [mul_nonneg (abs_nonneg (Real.log A)) (abs_nonneg (Real.log u)),
    mul_nonneg (abs_nonneg (Real.log B)) (abs_nonneg (Real.log u))]

theorem log_factors {E ι : Type*} [Fintype ι] [TopologicalSpace E] {K : Set E}
    (hK : IsCompact K) {f : ι → E → ℝ} (hf : ∀ i, ContinuousOn (f i) K) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ u : ℝ, 0 < u → u ≤ (∏ i, f i x)^2*r^2*2 →
      ∀ i, |Real.log (f i x)| ≤ C*(1+|Real.log u|) := by
  classical
  let g := fun i (x : E) => (∏ j ∈ univ.erase i, f j x)^2*r^2*2
  have hg (i : ι) : ContinuousOn (g i) K := by
    exact ((((continuousOn_finsetProd _ fun j _ => hf j).pow 2).mul
      continuousOn_const).mul continuousOn_const)
  choose A ha using fun i => hK.exists_bound_of_continuousOn (hf i)
  choose B hb using fun i => hK.exists_bound_of_continuousOn (hg i)
  let c := fun i => |Real.log (A i)| + |Real.log (B i)| + 1
  have hc (i : ι) : 0 ≤ c i := by unfold c; positivity
  refine ⟨∑ i, c i,sum_nonneg (fun i _ => hc i),?_⟩
  intro x hx u hu hl i
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (single_le_sum (f := c) (fun j _ => hc j) (mem_univ i)) (by positivity))
  have hp (t : ℝ) : t ≤ ‖t‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
  apply factor (a := f i x) (b := g i x) (by simpa using ha i x hx)
    ((hp _).trans (hb i x hx)) hu
  refine hl.trans_eq ?_
  rw [← mul_prod_erase _ _ (mem_univ i)]
  unfold g
  ring

end UniqueCFT.Rigidity.Velocity.LogBound
end
