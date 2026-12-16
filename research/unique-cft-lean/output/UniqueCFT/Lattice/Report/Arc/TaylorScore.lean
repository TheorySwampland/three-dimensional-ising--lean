module

public import UniqueCFT.Lattice.Report.Arc.TaylorRing
public import UniqueCFT.Lattice.Report.Arc.Report
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The gain derivative is a score with mean zero in every report
row. This remains an identity after evaluation on a finite arc. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {n : ℕ} {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {w : Weight} {a : P.menu.A} (B : Base A) (D : Step P n w a)
    (q : A ⊗[ℝ] Space P.menu.A) (h : Space P.menu.A)
    (z : Response.Block.Table n P.menu.A)

theorem logScore_analytic (y : P.menu.A) (u : Space P.menu.A) :
    AnalyticAt ℝ (fun v => fderiv ℝ (D.logLetter z y) v h) u :=
  ((ContinuousLinearMap.apply ℝ ℝ h).analyticAt _).comp (D.logLetter_analytic z y u).fderiv

theorem logScore_zero (u : Space P.menu.A) :
    (∑ y, probability D z y u * fderiv ℝ (D.logLetter z y) u h) = 0 := by
  have he (y : P.menu.A) : (fun v => Real.exp (D.logLetter z y v)) = probability D z y :=
    funext fun _ => Real.exp_log (Law.positive _ _)
  have hs : (fun v => ∑ y, Real.exp (D.logLetter z y v)) = fun _ => 1 := by
    funext v
    exact (Finset.sum_congr rfl (fun y _ => congrFun (he y) v)).trans
      (D.rule.block n (D.gain v) P.menu.mark z).total
  have ht := congrArg (fun f => fderiv ℝ f u h) hs
  have ha (y) (_ : y ∈ Finset.univ) : DifferentiableAt ℝ
      (fun v => Real.exp (D.logLetter z y v)) u :=
    (D.logLetter_analytic z y u).rexp'.differentiableAt
  change fderiv ℝ (fun v => ∑ y, Real.exp (D.logLetter z y v)) u h =
    fderiv ℝ (fun _ => (1:ℝ)) u h at ht
  rw [fderiv_fun_sum ha,sum_apply,fderiv_const_apply,zero_apply] at ht
  refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) ht
  rw [fderiv_exp (D.logLetter_analytic z y u).differentiableAt,smul_apply,smul_eq_mul]
  exact congrArg (· * _) (congrFun (he y) u).symm

theorem taylor_logScore_zero :
    (∑ y, (report B D q).value z y * taylor B q (fun u => fderiv ℝ (D.logLetter z y) u h)) =
      0 := by
  let v := fun y u => probability D z y u * fderiv ℝ (D.logLetter z y) u h
  have ha (y) : AnalyticAt ℝ (v y) (coefficient B.residue.toLinearMap q) :=
    (probability_analytic D z y _).mul (logScore_analytic D h z y _)
  have he : (fun u => ∑ y, v y u) = fun _ => 0 := funext (logScore_zero D h z)
  rw [← map_zero (algebraMap ℝ A),← taylor_const B q,← he,taylor_sum B q v ha]
  exact Finset.sum_congr rfl fun y _ =>
    (taylor_mul B q (probability_analytic D z y _) (logScore_analytic D h z y _)).symm

end UniqueCFT.Report.Arc
end
