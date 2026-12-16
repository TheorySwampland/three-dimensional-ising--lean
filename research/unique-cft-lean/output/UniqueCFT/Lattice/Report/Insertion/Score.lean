module

public import UniqueCFT.Lattice.Report.Insertion.Factor
public import UniqueCFT.Lattice.Report.Insertion.Gain
public import UniqueCFT.Lattice.Report.Lift.Components
import Mathlib.Tactic.Ring

/-! The weighted sum of one signed fine row and the derivative
of the coarse likelihood gives exactly the continuum block response.
No division by a row entry remains in that expression. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open QFTModel.Ising3D Response.Block
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Radial.Weight} {a : P.menu.A} {i : P.menu.I}
    (K : Kernel P.menu.A) (D : Radial.Step P n w a) (u : Radial.Space P.menu.A)
    (x : Site → P.menu.A) (L : Direction P i) (Y : TemperedField) (k : Index n)

/-- Fine row varied at a single site. -/
def rowScore (t : Table n P.menu.A) :=
  let Z := Coupling.shift (latticePoint 1 k.val) Y
  L.val (t k) Z / (K Z).mass (t k)

/-- Logarithmic variation of the central coarse likelihood. -/
def gainScore (β : ℝ) (t : Table n P.menu.A) :=
  let F := fun r => (D.rule.block n r P.menu.mark t).mass (x 0)
  β * (deriv F (D.gain u) / F (D.gain u))

theorem gainScore_eq (h : Radial.Space P.menu.A) (z : Site → P.menu.A) :
    gainScore D u x (fderiv ℝ D.gain u h) (localTable z 0) = D.response x u h 0 z := by
  rw [D.response_central,localTable_zero]
  rfl

theorem rowScore_weight (t : Table n P.menu.A) :
    blockMass K D u x Y 0 t * rowScore K L Y k t =
      L.val (t k) (Coupling.shift (latticePoint 1 k.val) Y) *
        (∏ j ∈ Finset.univ.erase k,
          (K (Coupling.shift (latticePoint 1 j.val) Y)).mass (t j)) *
        (D.rule.block n (D.gain u) P.menu.mark t).mass (x 0) := by
  rw [blockMass_zero,← Finset.mul_prod_erase _ _ (Finset.mem_univ k),rowScore]
  dsimp only
  rw [mul_right_comm, mul_right_comm ((K _).mass _) _ (_ / _),
    mul_div_cancel₀ _ ((K _).positive _).ne']

theorem gainScore_weight (β : ℝ) (t : Table n P.menu.A) :
    blockMass K D u x Y 0 t * gainScore D u x β t =
      (∏ j : Index n, (K (Coupling.shift (latticePoint 1 j.val) Y)).mass (t j)) *
        (deriv (fun r => (D.rule.block n r P.menu.mark t).mass (x 0)) (D.gain u) * β) := by
  rw [blockMass_zero,gainScore]
  dsimp only
  rw [mul_assoc,mul_left_comm _ β,mul_div_cancel₀ _ (Law.positive _ _).ne',mul_comm β]

theorem center_response (L : Direction P D.slot) (Δ β : ℝ) (X : TemperedField) :
    (∑ k : Index n, centerMean K D u x (fine n D.positive Δ X)
      (rowScore K L (fine n D.positive Δ X) k)) +
      centerMean K D u x (fine n D.positive Δ X) (gainScore D u x β) =
    response K L n D.positive Δ (D.gain u) β (x 0) X := by
  rw [response_sites]
  simp only [centerMean,rowScore_weight,gainScore_weight]
  rfl

end UniqueCFT.Report.Lift
end
