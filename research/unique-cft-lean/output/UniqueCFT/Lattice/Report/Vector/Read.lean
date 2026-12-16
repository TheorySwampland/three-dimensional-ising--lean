module

public import UniqueCFT.Lattice.Report.Vector.Derivative
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Tactic.Linarith

/-! The vector derivative has a finite table range. Reading it at
any fixed exterior gives exactly the scalar trial derivative, with
no leftover term from the cutoff. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open QFTModel.Ising3D Set Filter Metric
open scoped Classical ENNReal Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} (D : Step P n w a)
    (j : ℕ) (u h : Space P.menu.A) (x : Site → P.menu.A)

theorem vectorDerivative_compact : IsCompactOperator (D.vectorDerivative j u) := by
  let L := D.vectorDerivative j u
  let b := fun k : ℕ => if k ≤ 8*j then ‖L‖ else 0
  have hb : Tendsto b atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (8*j)] with k hk
    exact (ite_eq_right hk.not_ge).symm
  apply (isCompactOperator_iff_exists_mem_nhds_image_subset_compact _).mpr
  refine ⟨closedBall 0 1,closedBall_mem_nhds _ zero_lt_one,_,LpBox.compact hb,?_⟩
  rintro _ ⟨v,hv,rfl⟩ k
  have hh : ‖v‖ ≤ 1 := by simpa using hv
  by_cases hk : k ≤ 8*j
  · rw [show b k = ‖L‖ from ite_eq_left hk]
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (L v) k).trans
      ((L.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hh))
  have he : D.vectorDerivative j u v k = 0 :=
    funext fun y => D.vectorDerivative_off (lt_of_not_ge hk) u v y
  rw [he,norm_zero,show b k = 0 from ite_eq_right hk]

theorem vectorDerivative_term (k : ℕ) :
    term w x (D.vectorDerivative j u h) k =
      layer a (fun y => fderiv ℝ (D.trial (8*j) y) u h) k ((around 0 k).restrict x) := by
  rw [term,vectorDerivative_apply,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ w.pos.ne')]

theorem vectorDerivative_partial (m : ℕ) :
    ∑ k ∈ Finset.range (m+1), term w x (D.vectorDerivative j u h) k =
      fderiv ℝ (D.trial (8*j) (cut a m x)) u h := by
  induction m with
  | zero => rw [Finset.sum_range_one,vectorDerivative_term,layer]; rfl
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,vectorDerivative_term,layer]
    change fderiv ℝ (D.trial (8*j) (cut a m x)) u h +
      (fderiv ℝ (D.trial (8*j) (cut a (m+1) x)) u h -
       fderiv ℝ (D.trial (8*j) (cut a m (cut a (m+1) x))) u h) = _
    rw [cut_cut a x (Nat.le_succ m),add_sub_cancel]

theorem read_vectorDerivative :
    read w x (D.vectorDerivative j u h) = fderiv ℝ (D.trial (8*j) x) u h := by
  apply tendsto_nhds_unique ((term_summable w x (D.vectorDerivative j u h)).hasSum.tendsto_sum_nat)
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (8*j)] with m hm
  rw [D.vectorDerivative_partial,D.trial_cut hm]

end UniqueCFT.Report.Radial.Step
end
