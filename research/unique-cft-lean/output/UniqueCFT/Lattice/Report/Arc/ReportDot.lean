module

public import UniqueCFT.Lattice.Report.Arc.TaylorDot
public import UniqueCFT.Lattice.Report.Arc.TaylorScore
public import UniqueCFT.Lattice.Report.Arc.Score
import Mathlib.Tactic.Ring

/-! The derivative of an analytic report has the logarithmic score
used by the resampling kernel. The projected report agrees entrywise
with the report evaluated at the projected parameter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    {n : ℕ} {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {w : Weight} {a : P.menu.A}
    (b : Base A) (c : Base B) (π : A →ₐ[ℝ] B) (H : Differential A B)
    (D : Step P n w a) (q : A ⊗[ℝ] Space P.menu.A)
    (z : Response.Block.Table n P.menu.A) (y : P.menu.A)

theorem report_project :
    π ((report b D q).value z y) =
      (report c D (π.toLinearMap.rTensor _ q)).value z y :=
  taylor_project b c π q (probability_analytic D z y _)

theorem report_project_eq :
    (report b D q).project c π = report c D (π.toLinearMap.rTensor _ q) := by
  have h : ((report b D q).project c π).value =
      (report c D (π.toLinearMap.rTensor _ q)).value :=
    funext fun z => funext fun y => report_project b c π D q z y
  generalize (report b D q).project c π = u at *
  generalize report c D (π.toLinearMap.rTensor _ q) = v at *
  cases u
  cases v
  congr

theorem probability_derivative (h u : Space P.menu.A) :
    fderiv ℝ (probability D z y) u h =
      probability D z y u * fderiv ℝ (D.logLetter z y) u h := by
  have he : probability D z y = (fun v => Real.exp (D.logLetter z y v)) :=
    funext fun _ => (Real.exp_log (Law.positive _ _)).symm
  rw [he,fderiv_exp (D.logLetter_analytic z y u).differentiableAt,smul_apply,smul_eq_mul]

theorem report_dot :
    H.dot ((report b D q).value z y) =
      (report c D (H.project.toLinearMap.rTensor _ q)).value z y *
      ∑ i, H.dot (Module.finBasis ℝ A i) * taylor c (H.project.toLinearMap.rTensor _ q)
        (fun u => fderiv ℝ (D.logLetter z y) u (directions q i)) := by
  change H.dot (taylor b q (probability D z y)) = _
  rw [taylor_dot b c H q (probability_analytic D z y _),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [probability_derivative]
  rw [taylor_mul c _ (probability_analytic D z y _) (logScore_analytic D _ z y _),
    mul_left_comm]
  rfl

theorem report_logScore :
    H.logScore c (report b D q) z y =
      ∑ i, H.dot (Module.finBasis ℝ A i) * taylor c (H.project.toLinearMap.rTensor _ q)
        (fun u => fderiv ℝ (D.logLetter z y) u (directions q i)) := by
  rw [Differential.logScore,report_dot b c,report_project b c,← mul_assoc,
    Posterior.inverse_mul c ((report c D _).positive z y),one_mul]

end UniqueCFT.Report.Arc
end
