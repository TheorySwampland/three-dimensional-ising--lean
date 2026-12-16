module

public import UniqueCFT.Lattice.Report.Arc.Taylor
public import UniqueCFT.Lattice.Report.Arc.Posterior

/-! A stationary chart's actual block probabilities, evaluated on
finite coefficient arcs. The row sum remains exactly one. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {n : ℕ}
    {w : Weight} {a : P.menu.A}

def probability (D : Step P n w a) (z : Response.Block.Table n P.menu.A)
    (b : P.menu.A) (u : Space P.menu.A) : ℝ :=
  (D.rule.block n (D.gain u) P.menu.mark z).mass b

theorem probability_analytic (D : Step P n w a) (z : Response.Block.Table n P.menu.A)
    (b : P.menu.A) (u : Space P.menu.A) : AnalyticAt ℝ (probability D z b) u := by
  let v := fun j => Response.Block.U n (D.rule.test j) P.menu.mark z
  have hv := (D.analytic u).smul (analyticAt_const (v := v))
  exact ((D.rule.regular b).2 _).fun_comp hv

variable (B : Base A) (D : Step P n w a) (q : A ⊗[ℝ] Space P.menu.A)

def report : Reading B n P.menu.A where
  value z b := taylor B q (probability D z b)
  positive z b := by
    rw [residue_taylor]
    exact Law.positive _ _
  total z := by
    rw [←taylor_sum B q (probability D z) (fun b => probability_analytic D z b _)]
    have ht : (fun u => ∑ b, probability D z b u) = fun _ => 1 :=
      funext fun u => (D.rule.block n (D.gain u) P.menu.mark z).total
    rw [ht,taylor_const,map_one]

theorem report_matches : (report B D q).Matches D q :=
  fun z b => residue_taylor B q (probability D z b)

end UniqueCFT.Report.Arc
end
