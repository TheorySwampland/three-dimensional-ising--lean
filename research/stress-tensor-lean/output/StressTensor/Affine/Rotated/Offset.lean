module

public import StressTensor.Affine.Rotated.Frame
public import StressTensor.Affine.Rotated.Index.Representative
import UniqueCFT.Lattice.Fusion.Leg.Regular

/-! The central half-open cell represents every offset exactly once.
Odd lattice scale removes ties even for non-axial integral frames. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated.Frame

open QFTInfra.Foundation QFTModel.Ising3D StressTensor.Local Matrix
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le latticeRadius)

variable {s : ℕ} (f : Frame s)

theorem scaled_coord (hs : 0 < s) (i : Site) (d : Fin 3) :
    (s:ℝ)^2 * coord f.U 0 (latticePoint (Grid.mesh s) i) d =
      ((f.matrix.transpose.mulVec i d):ℝ) := by
  have hs' : (s:ℝ) ≠ 0 := by positivity
  simp only [coord, sub_zero, Grid.mesh_eq s hs, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    latticePoint, Int.cast_sum, Int.cast_mul, entry, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp

theorem no_tie (hs : Odd s) (i : Site) (d : Fin 3) (z : ℤ) :
    coord f.U 0 (latticePoint (Grid.mesh s) i) d + 1/2 ≠ z := by
  intro h
  have he : (s:ℤ)^2 = 2*((s:ℤ)^2*z - f.matrix.transpose.mulVec i d) := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [← f.scaled_coord hs.pos, ← h]
    ring
  have ho : Odd ((s:ℤ)^2) := ((Int.odd_natCast s).mpr hs).pow
  exact (Int.not_even_iff_odd.mpr ho) ⟨_, he.trans (two_mul _)⟩

theorem index_neg (hs : Odd s) (i : Site) : f.index (-i) = -f.index i := by
  have hp : latticePoint (Grid.mesh s) (-i) = -latticePoint (Grid.mesh s) i := by
    funext d
    simp [latticePoint]
  have hc : coord f.U 0 (latticePoint (Grid.mesh s) (-i)) =
      -coord f.U 0 (latticePoint (Grid.mesh s) i) := by
    rw [hp, coord, coord, sub_zero, sub_zero, mulVec_neg]
  funext d
  have he := Int.floor_eq_iff.mp
    (show ⌊coord f.U 0 (latticePoint (Grid.mesh s) i) d + 1/2⌋ = f.index i d from rfl)
  have ht := he.1.lt_of_ne (f.no_tie hs i d (f.index i d)).symm
  rw [Pi.neg_apply, index, owner, hc, Pi.neg_apply, Int.floor_eq_iff, Int.cast_neg]
  constructor <;> linarith

theorem index_radius (hs : 0 < s) (i : Site) (h : f.index i = 0) :
    latticeRadius i ≤ s := by
  have hn := center_near f.orthogonal 0 (latticePoint (Grid.mesh s) i)
  change ‖latticePoint (Grid.mesh s) i - center f.U 0 (f.index i)‖ ≤ 1 at hn
  have hz : latticePoint 1 0 = 0 := by funext d; simp [latticePoint]
  rw [h, center, hz, mulVec_zero, add_zero, sub_zero, UniqueCFT.Fusion.scaled_norm
    (Grid.mesh_pos s), Grid.mesh_eq s hs, inv_mul_le_iff₀ (by positivity : (0:ℝ)<s), mul_one] at hn
  exact_mod_cast hn

def offsets : Finset Site := (box s).filter fun i => f.index i = 0

abbrev Offset := ↥f.offsets

theorem mem_offsets (hs : 0 < s) (i : Site) : i ∈ f.offsets ↔ f.index i = 0 := by
  rw [offsets, Finset.mem_filter]
  exact and_iff_right_of_imp fun h =>
    mem_box_iff_latticeRadius_le.mpr (f.index_radius hs i h)

theorem representatives (hs : 0 < s) (i : Site) :
    ∃! r : f.Offset, ∃ j : Site, i = r.val + f.matrix.mulVec j := by
  have hm : i - f.step (f.index i) ∈ f.offsets :=
    (f.mem_offsets hs _).mpr (by rw [index_sub _ hs, sub_self])
  refine ⟨⟨_,hm⟩, ⟨f.index i,(sub_add_cancel _ _).symm⟩, ?_⟩
  rintro r ⟨j,hj⟩
  have hr : f.index r.val = 0 := (f.mem_offsets hs _).mp r.property
  have he : i - f.step j = r.val := sub_eq_iff_eq_add.mpr hj
  have he' := congrArg f.index he
  rw [f.index_sub hs,hr] at he'
  exact Subtype.ext (by change r.val = i - f.step (f.index i); rw [sub_eq_zero.mp he']; exact he.symm)

theorem card_offsets (hs : 0 < s) : Fintype.card f.Offset = s^3 := by
  rw [Fintype.card_coe]
  exact card_representatives s f.matrix f.gram hs f.offsets (f.representatives hs)

theorem injective_offset (hs : 0 < s) :
    Function.Injective (fun p : f.Offset × Site => p.1.val + f.step p.2) :=
  injective_representatives s f.matrix f.gram hs f.offsets (f.representatives hs)

end StressTensor.Affine.Rotated.Frame
end
