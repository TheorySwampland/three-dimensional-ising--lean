module

public import StressTensor.Local.Grid.Mask
public import StressTensor.TwoPoint.Geometry
public import UniqueCFT.Conformal.Radial.Mirror

/-! A rigid motion acts on the physical space, leaving the microscopic
spin lattice fixed. The location of every site is pulled back before
taking its coarse label. Each boundary belongs to just one cell. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Matrix UniqueCFT.Coupling
open StressTensor.Local.Grid (Box mesh)

variable {U : Tensor} {o x : Point 2} {s L M : ℕ} {i j : Site}

def coord (U : Tensor) (o x : Point 2) : Point 2 := U.transpose.mulVec (x-o)

def center (U : Tensor) (o : Point 2) (j : Site) : Point 2 :=
  o + U.mulVec (latticePoint 1 j)

def owner (U : Tensor) (o x : Point 2) : Site := fun d => ⌊coord U o x d + 1/2⌋

abbrev Labels (M : ℕ) := ↥(box M)

def origin (M : ℕ) : Labels M := ⟨0, by simp [box, Fintype.mem_piFinset]⟩

def domain (U : Tensor) (o : Point 2) (s L M : ℕ) : Finset Site :=
  (Box s L).filter fun i => ‖coord U o (latticePoint (mesh s) i)‖ ≤ M

def cell (U : Tensor) (o : Point 2) (s L M : ℕ) (j : Site) : Finset Site :=
  (domain U o s L M).filter fun i => owner U o (latticePoint (mesh s) i) = j

theorem coord_motion (g : Rigid) (x : Point 2) :
    coord g.Q g.shift x = g.motion.symm x := by
  rw [coord, sub_eq_add_neg]
  rfl

theorem coord_center (hU : U.transpose * U = 1) (o : Point 2) (j : Site) :
    coord U o (center U o j) = latticePoint 1 j := by
  rw [coord, center, add_sub_cancel_left, mulVec_mulVec, hU, one_mulVec]

theorem owner_center (hU : U.transpose * U = 1) (o : Point 2) (j : Site) :
    owner U o (center U o j) = j := by
  funext d
  rw [owner, coord_center hU, Int.floor_eq_iff, latticePoint, one_mul]
  constructor <;> linarith

theorem owner_in_box (h : ‖coord U o x‖ ≤ M) : owner U o x ∈ box M := by
  refine Fintype.mem_piFinset.mpr fun d => ?_
  have hc := (norm_le_pi_norm (coord U o x) d).trans h
  rw [Real.norm_eq_abs, abs_le] at hc
  change ⌊coord U o x d + 1/2⌋ ∈ Finset.Icc (-(M:ℤ)) M
  rw [Finset.mem_Icc, Int.le_floor, ← Int.lt_add_one_iff, Int.floor_lt]
  push_cast
  constructor <;> linarith

theorem mem_domain : i ∈ domain U o s L M ↔
    i ∈ Box s L ∧ ‖coord U o (latticePoint (mesh s) i)‖ ≤ M := Finset.mem_filter

theorem mem_cell : i ∈ cell U o s L M j ↔
    i ∈ domain U o s L M ∧ owner U o (latticePoint (mesh s) i) = j := Finset.mem_filter

theorem domain_subset (U : Tensor) (o : Point 2) (s L M : ℕ) :
    domain U o s L M ⊆ Box s L := Finset.filter_subset _ _

def label (U : Tensor) (o : Point 2) (s L M : ℕ) (i : ↥(domain U o s L M)) : Labels M :=
  ⟨owner U o (latticePoint (mesh s) i.val), owner_in_box (mem_domain.mp i.property).2⟩

theorem label_eq (i : ↥(domain U o s L M)) (j : Labels M) :
    label U o s L M i = j ↔ i.val ∈ cell U o s L M j.val := by
  rw [Subtype.ext_iff, mem_cell, and_iff_right i.property]
  rfl

theorem union_cells (U : Tensor) (o : Point 2) (s L M : ℕ) :
    Finset.univ.biUnion (fun j : Labels M => cell U o s L M j.val) = domain U o s L M := by
  ext i
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨j,_,hi⟩
    exact (mem_cell.mp hi).1
  intro hi
  exact ⟨label U o s L M ⟨i,hi⟩, Finset.mem_univ _, mem_cell.mpr ⟨hi,rfl⟩⟩

theorem disjoint_cells (U : Tensor) (o : Point 2) (s L M : ℕ) {i j : Site} (h : i ≠ j) :
    Disjoint (cell U o s L M i) (cell U o s L M j) :=
  Finset.disjoint_left.mpr fun _ hi hj => h ((mem_cell.mp hi).2.symm.trans (mem_cell.mp hj).2)

end StressTensor.Affine.Rotated
end
