module

public import StressTensor.Local.Embedding.Mask
public import StressTensor.Contact.CoarseScale
public import StressTensor.Contact.Test
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The actual odd rounding at fixed positive physical width. Both the
site cutoff and the coarse label cutoff lie in fixed observation boxes. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Embedding

open Filter QFTInfra.Foundation QFTModel.Ising3D
open StressTensor.Contact (physicalBox coarseSide coarseSide_pos)
open UniqueCFT.Report.Response.Block (owner)
open scoped Topology

variable {h C a : ℝ} {s M : ℕ}

theorem coarse_ratio (hh : 0 < h) :
    Tendsto (fun R : ℝ => (coarseSide h R:ℝ) / R) atTop (𝓝 h) := by
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ tendsto_inv_atTop_zero)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hu : |(coarseSide h R:ℝ) - h*R| ≤ 1 := Unit.oddWidth_distance (mul_pos hh hR).le
  rw [Real.dist_eq, div_sub' hR.ne', abs_div, abs_of_pos hR, ← one_div, mul_comm R h]
  exact div_le_div_of_nonneg_right hu hR.le

theorem coarse_mesh (hh : 0 < h) :
    Tendsto (fun a : ℝ => a * (coarseSide h a⁻¹:ℝ)) (𝓝[>] 0) (𝓝 h) := by
  simpa only [Function.comp_def, div_inv_eq_mul, mul_comm _ (_ : ℝ)] using
    (coarse_ratio hh).comp tendsto_inv_nhdsGT_zero

theorem coarse_tendsto (hh : 0 < h) :
    Tendsto (fun a : ℝ => coarseSide h a⁻¹) (𝓝[>] 0) atTop :=
  (Contact.coarse_width_tendsto hh).comp tendsto_inv_nhdsGT_zero

theorem rescale (hs : 0 < s) (a : ℝ) (i : Site) :
    latticePoint a i = (a*s) • latticePoint (Grid.mesh s) i := by
  rw [Grid.mesh_eq s hs]
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  funext j
  simp only [latticePoint, Pi.smul_apply, smul_eq_mul, mul_assoc,
    mul_inv_cancel_left₀ hs'.ne']

theorem physical_iff (ha : 0 < a) (hs : 0 < s) (hC : 0 ≤ C) (i : Site) :
    i ∈ physicalBox C a ↔ ‖latticePoint (Grid.mesh s) i‖ ≤ C / (a*s) := by
  have hp : 0 < a*(s:ℝ) := mul_pos ha (Nat.cast_pos.mpr hs)
  rw [show i ∈ physicalBox C a ↔ ‖latticePoint a i‖ ≤ C from
    ⟨Contact.norm_physicalBox ha hC, Contact.mem_physicalBox ha⟩,
    rescale hs a i, norm_smul, Real.norm_of_nonneg hp.le, le_div_iff₀' hp]

theorem physical_subset (ha : 0 < a) (hs : 0 < s) (hC : 0 ≤ C)
    (hM : C / (a*s) ≤ M) : physicalBox C a ⊆ Grid.Box s M :=
  fun i hi => (Grid.mem_box hs M i).mpr (((physical_iff ha hs hC i).mp hi).trans hM)

theorem eventual_subset (hh : 0 < h) (hC : 0 ≤ C) (hM : C / h < M) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), physicalBox C a ⊆ Grid.Box (coarseSide h a⁻¹) M := by
  have ht := (tendsto_const_nhds (x := C)).div (coarse_mesh hh) hh.ne'
  filter_upwards [self_mem_nhdsWithin, ht.eventually_le_const hM] with a ha hi
  exact physical_subset ha (coarseSide_pos _ _) hC hi

theorem offset_norm (hs : 0 < s) (o : Affine.Offset s) :
    ‖latticePoint (Grid.mesh s) o.val‖ ≤ 1 := by
  have hm := UniqueCFT.Report.Response.Block.cell_subset s o.property
  have he : o.val ∈ Grid.Box s 1 := by
    simp only [Grid.Box, Affine.domain, Nat.cast_one, mul_one, Nat.floor_natCast]
    exact hm
  simpa only [Nat.cast_one] using (Grid.mem_box hs 1 _).mp he

theorem owner_translate (hs : 0 < s) (o i : Site) :
    owner s (i-o) = Affine.Rotated.owner 1 (latticePoint (Grid.mesh s) o)
      (latticePoint (Grid.mesh s) i) := by
  rw [← Affine.Rotated.owner_axis hs]
  have he : latticePoint (Grid.mesh s) (i-o) =
      latticePoint (Grid.mesh s) i - latticePoint (Grid.mesh s) o := by
    ext j
    simp [latticePoint, mul_sub]
  unfold Affine.Rotated.owner Affine.Rotated.coord
  rw [he, sub_zero]

theorem label_bound {D : Finset Site} (hs : 0 < s) (hD : D ⊆ Grid.Box s M)
    (o : Affine.Offset s) : Affine.centers D s o.val ⊆ box (M+1) := by
  intro j hj
  rw [Affine.centers, Finset.mem_insert, Finset.mem_image] at hj
  rcases hj with rfl | ⟨i,hi,rfl⟩
  · simp [box, Fintype.mem_piFinset]
    positivity
  rw [owner_translate hs]
  apply Affine.Rotated.owner_in_box
  rw [Affine.Rotated.coord, Matrix.transpose_one, Matrix.one_mulVec, Nat.cast_add, Nat.cast_one]
  exact (norm_sub_le _ _).trans (add_le_add ((Grid.mem_box hs M i).mp (hD hi)) (offset_norm hs o))

end StressTensor.Local.Embedding
end
