module

public import UniqueCFT.Lattice.Report.Insertion.Cell

/-! Exact summation of the hidden letters at a fixed field. One
arbitrary central table test remains after all other fine labels
have been integrated out. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open QFTModel.Ising3D Response.Block
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Radial.Weight} {a : P.menu.A}
    (K : Kernel P.menu.A) (D : Radial.Step P n w a) (u : Radial.Space P.menu.A)
    (O : Finset Site) (x : Site → P.menu.A) (Y : TemperedField)

/-- Joint mass of the entire fine table and the coarse letter at one
site, before integrating the field. -/
def blockMass (j : Site) (t : Table n P.menu.A) : ℝ :=
  (∏ k : Index n, (K (Coupling.shift (latticePoint 1 (Formula.offset n j k).val) Y)).mass (t k)) *
    (D.rule.block n (D.gain u) P.menu.mark t).mass (x j)

def centerMean (F : Table n P.menu.A → ℝ) :=
  ∑ t, blockMass K D u x Y 0 t * F t

def tableWeight (F : Table n P.menu.A → ℝ) :=
  ∑ z : ↥(cells n O) → P.menu.A, record K (cells n O) (Update.fill _ a z) Y *
    (factor D u O x (Update.fill _ a z) * F (localTable (Update.fill _ a z) 0))

theorem record_factor (z : Site → P.menu.A) :
    record K (cells n O) z Y * factor D u O x z =
      ∏ j ∈ O, blockMass K D u x Y j (localTable z j) := by
  rw [record,cells_product D.positive O, factor,← Finset.prod_mul_distrib]
  rfl

theorem table_center (hO : 0 ∈ O) (F : Table n P.menu.A → ℝ) :
    tableWeight K D u O x Y F =
      centerMean K D u x Y F *
        ∏ j ∈ O.erase 0, ∑ t, blockMass K D u x Y j t := by
  refine Eq.trans ?_ (cells_center D.positive O hO a (blockMass K D u x Y) F)
  exact Finset.sum_congr rfl fun z _ => by rw [← mul_assoc,record_factor]

theorem table_unit : tableWeight K D u O x Y (fun _ => 1) =
    ∏ j ∈ O, ∑ t, blockMass K D u x Y j t := by
  refine Eq.trans ?_ (cells_sum D.positive O a (blockMass K D u x Y))
  exact Finset.sum_congr rfl fun z _ => by rw [mul_one,record_factor]

theorem blockMass_zero (t : Table n P.menu.A) :
    blockMass K D u x Y 0 t =
      (∏ k : Index n, (K (Coupling.shift (latticePoint 1 k.val) Y)).mass (t k)) *
        (D.rule.block n (D.gain u) P.menu.mark t).mass (x 0) := by
  rw [blockMass]
  apply congrArg (· * _)
  exact Finset.prod_congr rfl fun k _ => by
    rw [show (Formula.offset n 0 k).val = k.val by change k.val + n • (0:Site) = k.val; rw [smul_zero,add_zero]]

end UniqueCFT.Report.Lift
end
