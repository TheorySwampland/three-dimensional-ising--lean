module

public import UniqueCFT.Lattice.Strip.Window.Density.Marginal
public import UniqueCFT.Lattice.Strip.Window.PatchFactor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The finite physical density factors into the two local conditional
likelihoods and the joint likelihood of the two boundary records. -/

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

abbrev left := p.first ∪ b.first
abbrev right := p.second ∪ b.second

theorem left_inside : b.left ⊆ b.volume :=
  Finset.union_subset (Finset.subset_union_left.trans b.contain)
    ((Finset.subset_union_left.trans b.outside).trans Finset.sdiff_subset)

theorem right_inside : b.right ⊆ b.volume :=
  Finset.union_subset (Finset.subset_union_right.trans b.contain)
    ((Finset.subset_union_right.trans b.outside).trans Finset.sdiff_subset)

theorem disjoint_sides : Disjoint b.left b.right :=
  Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨p.disjoint,
        b.disjoint_right.mono_right (Finset.subset_union_right.trans b.outside)⟩,
     Finset.disjoint_union_right.mpr
      ⟨(b.disjoint_left.mono_right (Finset.subset_union_left.trans b.outside)).symm, b.separate⟩⟩

theorem disjoint_first : Disjoint p.first b.first :=
  b.disjoint_right.mono_right (Finset.subset_union_left.trans b.outside)

theorem disjoint_second : Disjoint p.second b.second :=
  b.disjoint_left.mono_right (Finset.subset_union_right.trans b.outside)

variable (ν : CriticalState) (x : PlaneSite → Bool)

theorem ratio_whole {S E V : Finset PlaneSite} (hd : Disjoint S E) (hv : S ∪ E ⊆ V) :
    ratio (planeLaw ν) S E (V \ (S ∪ E)) x =
      mass (planeLaw ν) V x * mass (planeLaw ν) E x /
        (mass (planeLaw ν) (S ∪ E) x * mass (planeLaw ν) (V \ S) x) := by
  have h : E ∪ (V \ (S ∪ E)) = V \ S := by
    ext i
    grind [Finset.disjoint_left]
  rw [ratio_eq, ← Finset.union_assoc, Finset.union_sdiff_of_subset hv, h]

theorem aux_read :
    (b.model ν).p (b.label x) =
      mass (planeLaw ν) (b.volume \ (p.first ∪ p.second)) x /
        mass (planeLaw ν) (b.first ∪ b.second) x := by
  change auxiliary (b.distribution ν) (b.label x) = _
  rw [auxiliary, exterior_mass, boundary_mass]

theorem reference_read :
    (b.model ν).g (b.label x).1 (core p x) ^ 2 =
      mass (planeLaw ν) b.left x * mass (planeLaw ν) b.right x := by
  refine (canonical_g_sq (π := b.distribution ν) (fun _ _ => planeLaw_weight_pos ν _)
    (b.label x).1 (core p x)).trans ?_
  rw [marginal, left_column, right_column, left, right,
    Finset.union_comm p.first, Finset.union_comm p.second, mass_union, mass_union]
  rfl

theorem relative_read :
    (b.model ν).D (b.label x) (core p x) ^ 2 =
      b.distribution ν (b.label x) (core p x) /
        ((b.model ν).p (b.label x) * (b.model ν).g (b.label x).1 (core p x) ^ 2) := by
  refine (spinWeights_ratio_sq (planeLaw ν) p.disjoint b.contain b.records (planeLaw_weight_pos ν)
    (b.label x) (core p x)).trans ?_
  exact congrArg (fun y => b.distribution ν (b.label x) (core p x) /
      ((b.model ν).p (b.label x) * y))
    (canonical_g_sq (π := b.distribution ν) (fun _ _ => planeLaw_weight_pos ν _) _ _).symm

/-- On one actual sample, the second ratio leaves the first interior
unobserved. This order avoids conditioning on the opposite core twice. -/
theorem density_sq :
    (b.model ν).D (b.label x) (core p x) ^ 2 =
      kernel (planeLaw ν) b.first b.second x *
      ratio (planeLaw ν) p.first b.first (b.volume \ b.left) x *
      ratio (planeLaw ν) p.second b.second ((b.volume \ p.first) \ b.right) x := by
  have hr : b.right ⊆ b.volume \ p.first := by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨b.right_inside hi, fun h =>
      Finset.disjoint_left.mp b.disjoint_sides (Finset.mem_union_left _ h) hi⟩
  rw [relative_read, distribution_read, aux_read, reference_read, kernel_eq,
    ratio_whole ν x b.disjoint_first b.left_inside, ratio_whole ν x b.disjoint_second hr,
    show (b.volume \ p.first) \ p.second = b.volume \ (p.first ∪ p.second) by ext i; grind]
  have hv (A) := (mass_pos (positive_planeLaw ν) A x).ne'
  unfold left right
  field_simp [hv]

end Buffer


end UniqueCFT.StripWindow
end
