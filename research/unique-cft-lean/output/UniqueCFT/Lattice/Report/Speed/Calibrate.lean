module

public import UniqueCFT.Lattice.Report.Speed.Gain
public import UniqueCFT.Analysis.Rigidity.Calibrate

/-! The finite correction to the gain is analytic on the whole
radial space whenever the response is analytic along analytic gains. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial

open QFTModel.Ising3D Rigidity
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {d n : ℕ}

theorem analytic_iterate (H : P.Certified d n) (w : Weight) (a : P.menu.A)
    (A : Space P.menu.A → ℝ → ℝ) (C q : ℝ) (k : ℕ)
    (hA : ∀ g : Space P.menu.A → ℝ, (∀ u, AnalyticAt ℝ g u) →
      ∀ u, AnalyticAt ℝ (fun v => A v (g v)) u) (u : Space P.menu.A) :
    AnalyticAt ℝ (fun v => Calibrate.iterate C q (gain P d n w a v) (A v) k) u := by
  induction k generalizing u with
  | zero => exact H.analytic_gain w a u
  | succ k ih =>
    have ht := (H.analytic_gain w a u).mul (analyticAt_const (v := (2*C)⁻¹))
    have hs := (hA _ ih u).sub (analyticAt_const (v := q))
    simp only [Calibrate.iterate,Calibrate.update,div_eq_mul_inv]
    exact (ih u).sub (ht.mul hs)

end UniqueCFT.Report.Radial
end
