module

public import UniqueCFT.Lattice.Narrow.Plane
public import Mathlib.Topology.MetricSpace.Thickening
import UniqueCFT.Lattice.Pinned.Coordinate
import Mathlib.Tactic.Linarith

/-! A fixed Euclidean buffer around the curve gives a fixed separation
in lattice units for every orientation. Both open and closed metric tubes
are compatible with the pointwise covering theorem. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Entropy

variable {a δ D u v : ℝ}

section Metric

variable {E : Type*} [PseudoMetricSpace E] {γ : ℝ → E} {x : E}

theorem InTube.of_thickening (hx : x ∈ Metric.thickening δ (γ '' Set.Icc u v)) :
    InTube γ u v δ x := by
  obtain ⟨_, ⟨t, ht, rfl⟩, hd⟩ := Metric.mem_thickening_iff.mp hx
  exact ⟨t, ht, hd.le⟩

theorem inTube_iff_cthickening (hγ : ContinuousOn γ (Set.Icc u v)) (hδ : 0 ≤ δ) :
    InTube γ u v δ x ↔ x ∈ Metric.cthickening δ (γ '' Set.Icc u v) := by
  rw [(isCompact_Icc.image_of_continuousOn hγ).cthickening_eq_biUnion_closedBall hδ]
  simp only [InTube, Set.mem_iUnion, Set.mem_image, Metric.mem_closedBall]
  constructor
  · rintro ⟨t, ht, hd⟩
    exact ⟨_, ⟨t, ht, rfl⟩, hd⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, hd⟩
    exact ⟨t, ht, hd⟩

end Metric

variable {γ : ℝ → ℂ} {ω : Circle × ℂ} {i j : PlaneSite}

theorem distance_le_radius (ha : 0 < a) (ω : Circle × ℂ) (i j : PlaneSite) :
    dist (a • Sweep.position ω i) (a • Sweep.position ω j) ≤
      2 * (a * (latticeRadius (planeEmbed i - planeEmbed j) : ℝ)) := by
  have h (u : PlaneSite) : ![(planeEmbed u) 1, (planeEmbed u) 2] = u := by
    funext k
    fin_cases k <;> rfl
  have he := PlaneShell.norm_le_radius ω (planeEmbed i) (planeEmbed j)
  rw [h, h] at he
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg ha.le, mul_left_comm]
  exact mul_le_mul_of_nonneg_left he ha.le

/-- Distances to the curve suffice even when the far endpoint is not
bounded independently of the box. -/
theorem tube_separation (ha : 0 < a) (hδ : δ ≤ D / 2)
    (hi : InTube γ u v δ (a • Sweep.position ω i))
    (hj : ∀ t ∈ Set.Icc u v, D ≤ dist (a • Sweep.position ω j) (γ t)) :
    D / 4 ≤ a * (latticeRadius (planeEmbed j - planeEmbed i) : ℝ) := by
  obtain ⟨t, ht, hd⟩ := hi
  have hr := (hj t ht).trans (dist_triangle _ (a • Sweep.position ω i) _)
  linarith only [hr, hd, hδ, distance_le_radius ha ω j i]

/-- The scale chosen for the seven-level geometry may be rounded up. -/
theorem tube_separation_radius (ha : 0 < a) (hδ : δ ≤ D / 2) (haD : a ≤ D / 64)
    (hi : InTube γ u v δ (a • Sweep.position ω i))
    (hj : ∀ t ∈ Set.Icc u v, D ≤ dist (a • Sweep.position ω j) (γ t)) :
    7 * ⌈(D / 64) / a⌉₊ ≤ latticeRadius (planeEmbed j - planeEmbed i) := by
  have hp : 0 < D := by linarith
  have hu := Nat.ceil_lt_add_one (show 0 ≤ D / 64 / a by positivity)
  have hr := tube_separation ha hδ hi hj
  have he : (7 : ℝ) * ⌈D / 64 / a⌉₊ ≤ (latticeRadius (planeEmbed j - planeEmbed i) : ℝ) := by
    apply (mul_le_mul_iff_right₀ ha).mp
    have ht := mul_lt_mul_of_pos_left hu ha
    rw [mul_add, mul_div_cancel₀ _ ha.ne'] at ht
    linarith
  exact_mod_cast he

end UniqueCFT.Narrow
end
