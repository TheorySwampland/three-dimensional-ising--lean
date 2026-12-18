module

public import StressTensor.Affine.Rotated.Integral
public import StressTensor.Affine.Rotated.Axis
public import StressTensor.Affine.Rotated.Size

/-! A lattice of physically rotated tile centers. The integer matrix
represents the whole displacement, including its positive scale. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated

open QFTInfra.Foundation QFTModel.Ising3D StressTensor.Local
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Matrix

structure Frame (s : ℕ) where
  U : Tensor
  orthogonal : U.transpose * U = 1
  integral : IntegralAt s U

namespace Frame

variable {s : ℕ} (f : Frame s)

def axis (s : ℕ) : Frame s := ⟨1, by simp, integral_one s⟩

def matrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => (f.integral i j).choose

theorem entry (i j : Fin 3) : (f.matrix i j : ℝ) = (s:ℝ) * f.U i j :=
  (f.integral i j).choose_spec.symm

theorem gram : f.matrix.transpose * f.matrix = (s:ℤ)^2 • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
  ext i j
  apply Int.cast_injective (α := ℝ)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, entry]
  calc
    _ = (s:ℝ)^2 * (f.U.transpose * f.U) i j := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.transpose_apply]
      ring
    _ = _ := by rw [f.orthogonal]; simp [Matrix.one_apply]

def step (j : Site) : Site := f.matrix.mulVec j

theorem step_zero : f.step 0 = 0 := Matrix.mulVec_zero _

theorem step_add (i j : Site) : f.step (i+j) = f.step i + f.step j := Matrix.mulVec_add _ _ _

theorem step_sub (i j : Site) : f.step (i-j) = f.step i - f.step j := Matrix.mulVec_sub _ _ _

theorem step_neg (i : Site) : f.step (-i) = -f.step i := Matrix.mulVec_neg _ _

theorem physical_step (hs : 0 < s) (j : Site) :
    latticePoint (Grid.mesh s) (f.step j) = f.U *ᵥ latticePoint 1 j := by
  have hs' : (s:ℝ) ≠ 0 := by positivity
  funext d
  simp only [latticePoint, Grid.mesh_eq s hs, step, Matrix.mulVec, dotProduct,
    Int.cast_sum, Int.cast_mul, entry, one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc (s:ℝ), inv_mul_cancel_left₀ hs']

def index (i : Site) : Site := owner f.U 0 (latticePoint (Grid.mesh s) i)

theorem index_zero : f.index 0 = 0 := by
  have he : latticePoint (Grid.mesh s) 0 = center f.U 0 0 := by
    have hz (a : ℝ) : latticePoint a 0 = 0 := by funext k; simp [latticePoint]
    simp [center, hz]
  rw [index, he, owner_center f.orthogonal]

theorem coord_step (hs : 0 < s) (j : Site) :
    coord f.U 0 (latticePoint (Grid.mesh s) (f.step j)) = latticePoint 1 j := by
  rw [coord, sub_zero, f.physical_step hs, mulVec_mulVec, f.orthogonal, one_mulVec]

theorem index_sub (hs : 0 < s) (i j : Site) :
    f.index (i - f.step j) = f.index i - j := by
  have he : latticePoint (Grid.mesh s) (i - f.step j) =
      latticePoint (Grid.mesh s) i - latticePoint (Grid.mesh s) (f.step j) := by
    funext d
    simp [latticePoint, mul_sub]
  have hh : coord f.U 0 (latticePoint (Grid.mesh s) (i - f.step j)) =
      coord f.U 0 (latticePoint (Grid.mesh s) i) - latticePoint 1 j := by
    rw [he, ← f.coord_step hs j]
    simp only [coord, sub_zero, mulVec_sub]
  funext d
  rw [Pi.sub_apply, index, index, owner, owner, hh, Pi.sub_apply, latticePoint, one_mul,
    sub_add_eq_add_sub, Int.floor_sub_intCast]

theorem index_step (hs : 0 < s) (j : Site) : f.index (f.step j) = j := by
  have h := f.index_sub hs (f.step j) j
  rw [sub_self, index_zero] at h
  exact sub_eq_zero.mp h.symm

theorem index_axis (hs : 0 < s) (i : Site) :
    (axis s).index i = UniqueCFT.Report.Response.Block.owner s i := owner_axis hs i

end Frame
end StressTensor.Affine.Rotated
end
