module

public import UniqueCFT.Lattice.Strip.Window.Density.Spectator

/-! The buffer law and the marginal masses seen on the two copies. -/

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

theorem four_mass (a : Pattern b.first) (c : Pattern b.second)
    (i : Pattern p.first) (j : Pattern p.second) :
    (∑ t, b.distribution ν ((a, c), t) (i, j)) = (planeLaw ν).toMeasure.real
      ((Entropy.cylinder i ∩ Entropy.cylinder j) ∩ (Entropy.cylinder a ∩ Entropy.cylinder c)) := by
  simp_rw [distribution_five]
  exact sum_inter_cylinder _ _ (((measurableSet_cylinder _).inter (measurableSet_cylinder _)).inter
    ((measurableSet_cylinder _).inter (measurableSet_cylinder _)))

theorem left_column (a : Pattern b.first) (i : Pattern p.first) :
    col (leftTable (b.distribution ν) a) i = pair (planeLaw ν) b.first p.first a i := by
  simp only [col, leftTable, Fintype.sum_prod_type, four_mass]
  refine Eq.trans ?_ (sum_inter_cylinder _ p.second
    ((measurableSet_cylinder a).inter (measurableSet_cylinder i)))
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Eq.trans ?_ (sum_inter_cylinder _ b.second
    (((measurableSet_cylinder a).inter (measurableSet_cylinder i)).inter (measurableSet_cylinder j)))
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  exact Set.ext fun _ => by simp only [Set.mem_inter_iff]; tauto

theorem right_column (c : Pattern b.second) (j : Pattern p.second) :
    col (rightTable (b.distribution ν) c) j = pair (planeLaw ν) b.second p.second c j := by
  simp only [col, rightTable, Fintype.sum_prod_type, four_mass]
  refine Eq.trans ?_ (sum_inter_cylinder _ p.first
    ((measurableSet_cylinder c).inter (measurableSet_cylinder j)))
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (sum_inter_cylinder _ b.first
    (((measurableSet_cylinder c).inter (measurableSet_cylinder j)).inter (measurableSet_cylinder i)))
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  exact Set.ext fun _ => by simp only [Set.mem_inter_iff]; tauto

theorem left_total (a : Pattern b.first) :
    (∑ c, row (leftTable (b.distribution ν) a) c) = weight (planeLaw ν) a := by
  rw [show (∑ c, row (leftTable (b.distribution ν) a) c) =
        ∑ i, col (leftTable (b.distribution ν) a) i from Finset.sum_comm]
  simp_rw [left_column]
  exact row_pair _ _ _

theorem right_total (c : Pattern b.second) :
    (∑ a, row (rightTable (b.distribution ν) c) a) = weight (planeLaw ν) c := by
  rw [show (∑ a, row (rightTable (b.distribution ν) c) a) =
        ∑ j, col (rightTable (b.distribution ν) c) j from Finset.sum_comm]
  simp_rw [right_column]
  exact row_pair _ _ _

theorem boundary_mass :
    (∑ t, PatternWeights.exterior (b.distribution ν) ((b.label x).1, t)) =
      mass (planeLaw ν) (b.first ∪ b.second) x := by
  rw [mass_union, pair]
  unfold PatternWeights.exterior
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  simp_rw [four_mass]
  refine Eq.trans ?_ (sum_inter_cylinder _ p.first
    ((measurableSet_cylinder _).inter (measurableSet_cylinder _)))
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (sum_inter_cylinder _ p.second
    (((measurableSet_cylinder _).inter (measurableSet_cylinder _)).inter (measurableSet_cylinder i)))
  refine Finset.sum_congr rfl fun j _ => ?_
  change (planeLaw ν).toMeasure.real ((_ ∩ _) ∩
    (Entropy.cylinder (readPattern b.first x) ∩ Entropy.cylinder (readPattern b.second x))) = _
  congr 1
  exact Set.ext fun _ => by simp only [Set.mem_inter_iff]; tauto

theorem exterior_mass :
    PatternWeights.exterior (b.distribution ν) (b.label x) =
      mass (planeLaw ν) (b.volume \ (p.first ∪ p.second)) x := by
  change ∑ z, (planeLaw ν).toMeasure.real
    (Entropy.cylinder ((recordPattern p.disjoint b.contain b.records).symm (b.label x, z))) = _
  rw [← (split p.disjoint rfl).sum_comp]
  simp only [recordPattern, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    Prod.map, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Equiv.symm_apply_apply, cylinder_split_symm]
  have h : b.records.symm (b.label x) = readPattern (b.volume \ (p.first ∪ p.second)) x :=
    b.records.symm_apply_apply (readPattern _ x)
  rw [h]
  refine Eq.trans ?_ (sum_inter_cylinder _ (p.first ∪ p.second)
    (measurableSet_cylinder (readPattern (b.volume \ (p.first ∪ p.second)) x)))
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Set.inter_comm]

end Buffer


end UniqueCFT.StripWindow
end
