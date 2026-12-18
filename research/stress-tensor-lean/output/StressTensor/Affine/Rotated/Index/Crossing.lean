module

public import StressTensor.Affine.Rotated.Index.Band
public import StressTensor.Affine.Rotated.Size
import UniqueCFT.Lattice.Fusion.Leg.Regular

/-! Detect a change of coarse label by crossing one of the two integer
thresholds adjacent to the first point. The number of candidate thresholds
depends on the side length only, uniformly in the origin of the grid. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open StressTensor.Local

variable {U : Tensor} {D : Finset Site} {a i j : Site} {s w l : ℕ} {M : ℝ}

theorem height_sub (U : Tensor) (d : Fin 3) (i j : Site) :
    height U d i - height U d j =
      U.transpose.mulVec (latticePoint 1 (i-j)) d := by
  simp only [height, ← Finset.sum_sub_distrib, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, latticePoint, Pi.sub_apply, Int.cast_sub, one_mul, mul_sub]

theorem height_bound (hU : U.transpose * U = 1) (d : Fin 3) (i j : Site) :
    |height U d i - height U d j| ≤ 2 * (latticeRadius (i-j):ℝ) := by
  rw [height_sub, ← Real.norm_eq_abs]
  refine (norm_le_pi_norm _ d).trans ((norm_mulVec (transpose_orthogonal hU) _).trans_eq ?_)
  rw [UniqueCFT.Fusion.scaled_norm zero_lt_one,one_mul]

namespace Crossing

def phase (U : Tensor) (o : Point 2) (s : ℕ) (d : Fin 3) (x : Site) : ℝ :=
  coord U o (latticePoint (Grid.mesh s) x) d + 1/2

theorem phase_eq (hs : 1 ≤ s) (U : Tensor) (o : Point 2) (d : Fin 3) (x : Site) :
    phase U o s d x = (s:ℝ)⁻¹ * height U d x - U.transpose.mulVec o d + 1/2 := by
  have he : latticePoint (Grid.mesh s) x = (s:ℝ)⁻¹ • latticePoint 1 x := by
    ext k
    simp [latticePoint, Grid.mesh_eq s hs]
  rw [phase, he, coord, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  simp only [height,Matrix.mulVec,dotProduct,Matrix.transpose_apply,latticePoint,one_mul]

theorem phase_dist (hs : 1 ≤ s) (U : Tensor) (o : Point 2) (d : Fin 3) (i j : Site) :
    s * |phase U o s d i - phase U o s d j| = |height U d i - height U d j| := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s from hs)
  rw [phase_eq hs, phase_eq hs, add_sub_add_right_eq_sub, sub_sub_sub_cancel_right,
    ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hs'), mul_inv_cancel_left₀ hs'.ne']

def levels (b M : ℝ) : Finset ℤ :=
  Finset.Icc (⌊b⌋ - ⌈2*M⌉₊ - 2) (⌊b⌋ + ⌈2*M⌉₊ + 2)

theorem card_levels (hM : 1 ≤ M) (b : ℝ) :
    ((levels b M).card : ℝ) ≤ 11*M := by
  have he : (levels b M).card = 2*⌈2*M⌉₊ + 5 := by
    rw [levels, Int.card_Icc]
    omega
  rw [he]
  push_cast
  linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*M), hM]

theorem mem_levels {u b : ℝ} (hu : |u-b| ≤ 2*M) :
    ⌊u⌋ ∈ levels b M ∧ ⌊u⌋ + 1 ∈ levels b M := by
  have h := Nat.le_ceil (2*M)
  rw [abs_le] at hu
  simp only [levels, Finset.mem_Icc]
  constructor <;> constructor <;> apply Int.cast_le (R := ℝ) |>.mp <;> push_cast <;>
    linarith only [h, hu, Int.floor_le u, Int.lt_floor_add_one u,
      Int.floor_le b, Int.lt_floor_add_one b]

theorem crossing {u v b : ℝ} (hu : |u-b| ≤ 2*M) (hne : ⌊u⌋ ≠ ⌊v⌋) :
    ∃ k ∈ levels b M, |u - (k:ℝ)| ≤ |u-v| := by
  obtain ⟨hm, hp⟩ := mem_levels hu
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨_, hp, ?_⟩
    have he : ((⌊u⌋:ℝ)+1) ≤ ⌊v⌋ := by exact_mod_cast Int.add_one_le_of_lt h
    push_cast
    rw [abs_le]
    constructor <;> linarith only [he, Int.lt_floor_add_one u, Int.floor_le v,
      neg_le_abs (u-v), abs_nonneg (u-v)]
  refine ⟨_, hm, ?_⟩
  have he : ((⌊v⌋:ℝ)+1) ≤ ⌊u⌋ := by exact_mod_cast Int.add_one_le_of_lt h
  rw [abs_le]
  constructor <;> linarith only [he, Int.lt_floor_add_one v, Int.floor_le u,
    le_abs_self (u-v), abs_nonneg (u-v)]

end Crossing

end StressTensor.Affine.Rotated
end
