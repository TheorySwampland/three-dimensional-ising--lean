module

public import UniqueCFT.Lattice.Strip.Window.Density.Table

/-! The masses of spectator coordinates on each independent copy. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D Transfer Likelihood

namespace Buffer

set_option synthInstance.maxSize 512

variable {p : Pair} (b : Buffer p)

open PatternWeights

variable (ν : CriticalState) (x : PlaneSite → Bool)

abbrev leftRest :=
  Pattern p.second × Pattern b.second × b.Rest

abbrev rightRest :=
  Pattern p.first × Pattern b.first × b.Rest

def leftLabel : b.leftRest :=
  (readPattern p.second x, readPattern b.second x, readPattern b.rest x)

def rightLabel : b.rightRest :=
  (readPattern p.first x, readPattern b.first x, readPattern b.rest x)

theorem distribution_five (a : Pattern b.first) (c : Pattern b.second) (t : b.Rest)
    (i : Pattern p.first) (j : Pattern p.second) :
    b.distribution ν ((a, c), t) (i, j) = (planeLaw ν).toMeasure.real
      (((Entropy.cylinder i ∩ Entropy.cylinder j) ∩ (Entropy.cylinder a ∩ Entropy.cylinder c)) ∩
        Entropy.cylinder t) := by
  simp only [distribution, spinTable, recordPattern, records, exteriorPattern,
    Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, Equiv.refl_symm,
    Equiv.refl_apply, cylinder_split_symm, Set.inter_assoc]

theorem distribution_block (i : Pattern p.first) (j : Pattern p.second) :
    b.distribution ν (b.label x) (i, j) = (planeLaw ν).toMeasure.real
      ((Entropy.cylinder i ∩ Entropy.cylinder j) ∩
        Entropy.cylinder (readPattern (b.volume \ (p.first ∪ p.second)) x)) := by
  have h : b.records.symm (b.label x) = readPattern (b.volume \ (p.first ∪ p.second)) x :=
    b.records.symm_apply_apply (readPattern _ x)
  simp only [distribution, spinTable, recordPattern, Equiv.symm_trans_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map, Equiv.prodComm_symm,
    Equiv.prodComm_apply, Prod.swap_prod_mk, h, cylinder_split_symm]

theorem left_row :
    row (leftTable (b.distribution ν) (readPattern b.first x)) (b.leftLabel x) =
      mass (planeLaw ν) (b.volume \ p.first) x := by
  change (∑ i, b.distribution ν (b.label x) (i, readPattern p.second x)) = _
  rw [← b.union_left, mass_union, pair]
  simp_rw [distribution_block, Set.inter_assoc, Set.inter_comm (Entropy.cylinder _)
    (Entropy.cylinder (readPattern p.second x) ∩ _)]
  exact sum_inter_cylinder _ _ ((measurableSet_cylinder _).inter (measurableSet_cylinder _))

theorem right_row :
    row (rightTable (b.distribution ν) (readPattern b.second x)) (b.rightLabel x) =
      mass (planeLaw ν) (b.volume \ p.second) x := by
  change (∑ j, b.distribution ν (b.label x) (readPattern p.first x, j)) = _
  rw [← b.union_right, mass_union, pair]
  refine Eq.trans ?_ (sum_inter_cylinder _ p.second ((measurableSet_cylinder _).inter (measurableSet_cylinder _)))
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [distribution_block, Set.inter_right_comm]

end Buffer


end UniqueCFT.StripWindow
end
