module

public import StressTensor.Local.Grid.Lift
public import UniqueCFT.Lattice.Even.Moment
import UniqueCFT.Lattice.Fusion.Leg.Regular
import Mathlib.Tactic.Linarith

/-! Physical support of the finite grid, and masks stable away from a
null set.  Stability is closed under all finite Boolean operations. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Grid

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Sampling
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Topology

def mesh (s : ℕ) := (width s)⁻¹

theorem mesh_pos (s : ℕ) : 0 < mesh s := inv_pos.mpr (width_pos s)

theorem mesh_eq (s : ℕ) (hs : 0 < s) : mesh s = (s:ℝ)⁻¹ := by
  rw [mesh,width_eq s hs]

theorem mesh_limit : Tendsto mesh atTop (𝓝[>] 0) := by
  refine (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  exact (mesh_eq s hs).symm

theorem vanishes : IsVanishingMesh mesh :=
  ⟨mesh_pos,mesh_limit.mono_right nhdsWithin_le_nhds⟩

theorem mem_box {s : ℕ} (hs : 0 < s) (L : ℕ) (i : Site) :
    i ∈ Box s L ↔ ‖latticePoint (mesh s) i‖ ≤ (L:ℝ) := by
  have h : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  change i ∈ ConstructiveQFT.Model.Ising3D.ScalingLimit.box ⌊(s:ℝ) * L⌋₊ ↔ _
  rw [mem_box_iff_latticeRadius_le,Nat.le_floor_iff (by positivity),
    UniqueCFT.Fusion.scaled_norm (mesh_pos s),mesh_eq s hs,inv_mul_le_iff₀ h]

theorem grid_support {s L : ℕ} (hs : 0 < s) {x : Point 2}
    (hi : (grid s).site x ∈ Box s L) : ‖x‖ ≤ (L:ℝ) + 1 := by
  have hi' := (mem_box hs L _).mp hi
  have h₁ : mesh s ≤ 1 := by
    rw [mesh_eq s hs]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hs)
  have h₂ := ((grid s).close x).trans h₁
  rw [norm_sub_rev] at h₂
  exact (norm_le_norm_sub_add x (latticePoint (mesh s) ((grid s).site x))).trans
    ((add_le_add h₂ hi').trans_eq (add_comm _ _))

/-- Only almost-everywhere eventual membership is used. -/
def Stable (m : ℕ → Finset Site) : Prop :=
  ∃ A : Set (Point 2), ∀ᵐ x ∂volume, ∀ᶠ s in atTop, (grid s).site x ∈ m s ↔ x ∈ A

theorem stable_box (L : ℕ) : Stable (fun s => Box s L) := by
  have hb : ∀ᵐ x ∂(volume : Measure (Point 2)), x ∉ Metric.sphere 0 (L:ℝ) := by
    simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using volume.addHaar_sphere (0 : Point 2) (L:ℝ)
  refine ⟨{x | ‖x‖ ≤ (L:ℝ)},?_⟩
  filter_upwards [hb] with x hx
  rw [Metric.mem_sphere,dist_zero_right] at hx
  have ht := (tendsto_site vanishes grid x).norm
  rcases lt_or_gt_of_ne hx with hl|hl
  · filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds hl)] with s hs h
    exact iff_of_true ((mem_box hs L _).mpr h.le) hl.le
  filter_upwards [eventually_gt_atTop 0,ht.eventually (lt_mem_nhds hl)] with s hs h
  exact iff_of_false (fun h' => (not_le_of_gt h) ((mem_box hs L _).mp h')) hl.not_ge

variable {m m' : ℕ → Finset Site}

theorem Stable.inter (h : Stable m) (h' : Stable m') : Stable (fun s => m s ∩ m' s) := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨B,hB⟩ := h'
  refine ⟨A ∩ B,?_⟩
  filter_upwards [hA,hB] with x hx hy
  filter_upwards [hx,hy] with s hs ht
  rw [Finset.mem_inter,hs,ht,Set.mem_inter_iff]

theorem Stable.union (h : Stable m) (h' : Stable m') : Stable (fun s => m s ∪ m' s) := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨B,hB⟩ := h'
  refine ⟨A ∪ B,?_⟩
  filter_upwards [hA,hB] with x hx hy
  filter_upwards [hx,hy] with s hs ht
  rw [Finset.mem_union,hs,ht,Set.mem_union]

theorem Stable.sdiff (h : Stable m) (h' : Stable m') : Stable (fun s => m s \ m' s) := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨B,hB⟩ := h'
  refine ⟨A \ B,?_⟩
  filter_upwards [hA,hB] with x hx hy
  filter_upwards [hx,hy] with s hs ht
  rw [Finset.mem_sdiff,hs,ht,Set.mem_sdiff]

end StressTensor.Local.Grid
