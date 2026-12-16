module

public import UniqueCFT.Lattice.Report.Arc.ExpSeries
public import UniqueCFT.Lattice.Report.Arc.ExpRing
public import UniqueCFT.Lattice.Report.Arc.TaylorCompose

/-! Analytic Taylor evaluation and exponentiation commute. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Null
open scoped TensorProduct Classical

variable {A E : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (B : Base A) (q : A ⊗[ℝ] E)
    {f : E → ℝ}

theorem taylor_natPow (hf : AnalyticAt ℝ f (coefficient B.residue.toLinearMap q))
    (m : ℕ) : taylor B q (fun y => (f y)^m) = (taylor B q f)^m := by
  induction m with
  | zero => simp only [pow_zero,taylor_const,map_one]
  | succ m ih =>
    simp only [pow_succ]
    rw [taylor_mul B q (f := fun y => f y ^ m) (hf.pow m) hf,ih]

theorem taylor_finiteExp (hf : AnalyticAt ℝ f (coefficient B.residue.toLinearMap q))
    (m : ℕ) : taylor B q (fun y => finiteExp m (f y)) = finiteExp m (taylor B q f) := by
  induction m with
  | zero => simp only [finiteExp,Finset.sum_range_zero,taylor_const,map_zero]
  | succ m ih =>
    simp only [Jet.finiteExp_step]
    have ha : AnalyticAt ℝ (fun y => (m.factorial:ℝ)⁻¹ • (f y)^m)
        (coefficient B.residue.toLinearMap q) := analyticAt_const.mul (hf.pow m)
    rw [taylor_add B q (Jet.analytic_finiteExp hf _) ha,ih,
      taylor_smul B q (f := fun y => (f y)^m) _ (hf.pow _),taylor_natPow B q hf]

theorem taylor_expRing (hf : AnalyticAt ℝ f (coefficient B.residue.toLinearMap q)) :
    taylor B q (fun y => Real.exp (f y)) = expRing B (taylor B q f) := by
  let c := f (coefficient B.residue.toLinearMap q)
  let g := fun y => f y - c
  have hg : AnalyticAt ℝ g (coefficient B.residue.toLinearMap q) := hf.sub analyticAt_const
  have he : taylor B q (fun y => Real.exp (g y)) = taylor B q (fun y => finiteExp B.order (g y)) := by
    rw [Jet.expansion,Jet.expansion]
    exact Finset.sum_congr rfl fun n hn =>
      Jet.exp_truncate B q hg (sub_self _) _ _ (Finset.mem_range.mp hn)
  have ht : taylor B q g = taylor B q f - algebraMap ℝ A c := by
    rw [show g = fun y => f y - c from rfl,taylor_sub B q hf analyticAt_const,taylor_const]
  have hs : (fun y => Real.exp (f y)) = fun y => Real.exp c • Real.exp (g y) := by
    funext y
    rw [smul_eq_mul,←Real.exp_add,show c + g y = f y by unfold g; exact add_sub_cancel _ _]
  rw [hs,taylor_smul B q _ hg.rexp',he,taylor_finiteExp B q hg,ht,expRing,residue_taylor]

end UniqueCFT.Report.Arc
end
