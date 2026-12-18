module

public import StressTensor.KernelGerm.Basic
public import UniqueCFT.Lattice.Observation.CellSupport
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Moving lattice cubes and an exterior exhaustion containing the
entire first shell. The support estimates are uniform on each compact
subset of either open region. -/

@[expose] public section
noncomputable section
namespace StressTensor.Kernel

open Filter MeasureTheory Metric QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Transfer UniqueCFT.Observation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open KernelGerm (Covers)
open scoped Topology

def inner (a : ℕ → ℝ) (o : ℕ → Site) (m : ℝ) (n : ℕ) : Finset Site :=
  translate (o n) (box ⌊m / a n⌋₊)

def outer (a : ℕ → ℝ) (o : ℕ → Site) (m : ℝ) (n : ℕ) : Finset Site :=
  translate (o n) (box (⌊m / a n⌋₊ + 1 + ⌊(n : ℝ) / a n⌋₊) \ box ⌊m / a n⌋₊)

variable {a : ℕ → ℝ} {o : ℕ → Site} {x : Point 2} {m t : ℝ} {i : Site} {n : ℕ}

theorem mem_inner :
    i ∈ inner a o m n ↔ latticeRadius (i - o n) ≤ ⌊m / a n⌋₊ := by
  rw [inner, mem_translate]
  exact mem_box_iff_latticeRadius_le

theorem mem_outer : i ∈ outer a o m n ↔
    latticeRadius (i - o n) ≤ ⌊m / a n⌋₊ + 1 + ⌊(n : ℝ) / a n⌋₊ ∧
      ⌊m / a n⌋₊ < latticeRadius (i - o n) := by
  rw [outer, mem_translate, Finset.mem_sdiff, ← not_le]
  exact and_congr mem_box_iff_latticeRadius_le (not_congr mem_box_iff_latticeRadius_le)

theorem layer_subset (a : ℕ → ℝ) (o : ℕ → Site) (m : ℝ) (n : ℕ) :
    shell (o n) (⌊m / a n⌋₊ + 1) ⊆ outer a o m n := by
  intro i hi
  rw [mem_outer, mem_shell.mp hi]
  exact ⟨Nat.le_add_right _ _, Nat.lt_succ_self _⟩

theorem mem_inner_iff (ha : IsVanishingMesh a) (hm : 0 ≤ m) :
    i ∈ inner a o m n ↔ dist (latticePoint (a n) i) (latticePoint (a n) (o n)) ≤ m := by
  rw [mem_inner, Nat.le_floor_iff (div_nonneg hm (ha.1 n).le),
    site_distance (ha.1 n), le_div_iff₀' (ha.1 n)]

theorem outer_dist (ha : IsVanishingMesh a) (hm : 0 ≤ m) (hi : i ∈ outer a o m n) :
    m < dist (latticePoint (a n) i) (latticePoint (a n) (o n)) :=
  lt_of_not_ge fun h => (mem_outer.mp hi).2.not_ge (mem_inner.mp ((mem_inner_iff ha hm).mpr h))

theorem compact_inside {D : Set (Point 2)} (hc : IsCompact D) (hm : 0 < m)
    (hd : D ⊆ ball x m) :
    ∃ b : ℝ, 0 < b ∧ b < m ∧ ∀ z ∈ D, dist z x ≤ b := by
  rcases D.eq_empty_or_nonempty with rfl | hn
  · exact ⟨m / 2, half_pos hm, half_lt_self hm, by simp⟩
  obtain ⟨z, hz, he⟩ := hc.exists_isMaxOn hn (continuous_id.dist continuous_const).continuousOn
    (f := fun w => dist w x)
  obtain ⟨b, hb, ht⟩ := exists_between (mem_ball.mp (hd hz))
  exact ⟨b, dist_nonneg.trans_lt hb, ht, fun _ hw => (he hw).trans hb.le⟩

theorem compact_outside {D : Set (Point 2)} (hc : IsCompact D)
    (hd : D ⊆ {w | m < dist w x}) :
    ∃ b : ℝ, m < b ∧ ∀ z ∈ D, b ≤ dist z x := by
  rcases D.eq_empty_or_nonempty with rfl | hn
  · exact ⟨m + 1, lt_add_one _, by simp⟩
  obtain ⟨z, hz, he⟩ := hc.exists_isMinOn hn (continuous_id.dist continuous_const).continuousOn
    (f := fun w => dist w x)
  exact ⟨dist z x, hd hz, fun _ hw => he hw⟩

variable (ha : IsVanishingMesh a)
    (ho : Tendsto (fun n => latticePoint (a n) (o n)) atTop (𝓝 x))

include ha ho in
theorem covers_inner (hm : 0 < m) : Covers a (inner a o m) (ball x m) := by
  intro D hc hd
  obtain ⟨b, _, hb, he⟩ := compact_inside hc hm hd
  filter_upwards [Metric.tendsto_nhds.mp ho _ (sub_pos.mpr hb)] with n hn i hi
  rw [mem_inner_iff ha hm.le]
  refine (dist_triangle _ x _).trans ?_
  rw [dist_comm x]
  exact (add_le_add (he _ hi) hn.le).trans_eq (add_sub_cancel _ _)

include ha ho in
theorem covers_outer (hm : 0 < m) : Covers a (outer a o m) {w | m < dist w x} := by
  intro D hc hd
  obtain ⟨b, hb, he⟩ := compact_outside hc hd
  obtain ⟨d, hd'⟩ := hc.isBounded.subset_closedBall x
  filter_upwards [Metric.tendsto_nhds.mp ho _ (sub_pos.mpr hb),
    Metric.tendsto_nhds.mp ho _ one_pos, tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (d + 1))] with n hn hn' hn'' i hi
  rw [mem_outer]
  constructor
  · have hm' : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    refine (show latticeRadius (i - o n) ≤ ⌊(n : ℝ) / a n⌋₊ from ?_).trans (Nat.le_add_left _ _)
    rw [← mem_inner, mem_inner_iff ha hm']
    refine (dist_triangle _ x _).trans ?_
    rw [dist_comm x]
    exact (add_le_add (mem_closedBall.mp (hd' hi)) hn'.le).trans hn''
  · by_contra! h
    have h₁ := (mem_inner_iff ha hm.le).mp (mem_inner.mpr h)
    have h₂ := (he _ hi).trans (dist_triangle _ (latticePoint (a n) (o n)) x)
    linarith only [h₁, h₂, hn]

include ha ho in
theorem gap (hm : 0 < m) (ht : m < t) :
    Nonempty (RadialGap a (inner a o m) (outer a o t)) := by
  let d := (t - m) / 3
  have hd : 0 < d := by unfold d; positivity
  refine ⟨⟨x, m + d, t - d, by positivity, by unfold d; linarith, ?_, ?_⟩⟩
  · filter_upwards [Metric.tendsto_nhds.mp ho _ hd] with n hn i hi
    exact (dist_triangle _ (latticePoint (a n) (o n)) x).trans
      (add_le_add ((mem_inner_iff ha hm.le).mp hi) hn.le)
  filter_upwards [Metric.tendsto_nhds.mp ho _ hd] with n hn i hi
  have h := (outer_dist ha (hm.trans ht).le hi).trans_le (dist_triangle _ x _)
  rw [dist_comm x] at h
  linarith only [h, hn]

end StressTensor.Kernel
end
