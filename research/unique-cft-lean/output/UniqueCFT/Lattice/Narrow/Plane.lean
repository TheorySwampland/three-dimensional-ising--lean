module

public import UniqueCFT.Lattice.Narrow.Metric
public import UniqueCFT.Lattice.Record.Reflection
public import UniqueCFT.Lattice.PlaneBlock
public import UniqueCFT.Entropy.SweepSample
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Apply the finite curve cover to any sample of the critical time-zero
plane. Mesh size and tube width enter only through their sum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT.Entropy UniqueCFT.Mixing

variable {a δ D u v : ℝ} {γ : ℝ → ℂ} {ω : Circle × ℂ} {n : ℕ}
    {S : Finset PlaneSite} {T : Finset ↥(box n)}

/-- Projection to the physical plane in the chosen Euclidean frame. -/
def point (a : ℝ) (ω : Circle × ℂ) (i : Site) : ℂ :=
  a • Sweep.position ω ![i 1, i 2]

@[simp] theorem point_plane (a : ℝ) (ω : Circle × ℂ) (i : PlaneSite) :
    point a ω (planeEmbed i) = a • Sweep.position ω i := by
  have he : ![(planeEmbed i) 1, (planeEmbed i) 2] = i := by
    funext j
    fin_cases j <;> rfl
  rw [point, he]

theorem radius_le_distance (ha : 0 < a) (ω : Circle × ℂ) (i j : PlaneSite) :
    a * (latticeRadius (planeEmbed i - planeEmbed j) : ℝ) ≤
      dist (a • Sweep.position ω i) (a • Sweep.position ω j) := by
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg ha.le,
    Sweep.position, Sweep.position, ← map_sub, add_sub_add_right_eq_sub, LinearIsometryEquiv.norm_map]
  apply mul_le_mul_of_nonneg_left _ ha.le
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => ((planeEmbed i - planeEmbed j) k).natAbs)
  rw [latticeRadius, hk, Nat.cast_natAbs, Int.cast_abs, Pi.sub_apply, Int.cast_sub]
  fin_cases k
  · simp [planeEmbed]
  · simpa [planeEmbed] using Complex.abs_re_le_norm (Sweep.embed i - Sweep.embed j)
  · simpa [planeEmbed] using Complex.abs_im_le_norm (Sweep.embed i - Sweep.embed j)

/-- Uniform diameter in physical units, suitable for the two outer shells. -/
theorem tube_diameter (ha : 0 < a) (hγ : BoundedVariationOn γ (Set.Icc u v))
    (ht : ∀ i ∈ S, InTube γ u v δ (a • Sweep.position ω i))
    {i j : PlaneSite} (hi : i ∈ S) (hj : j ∈ S) :
    a * (latticeRadius (planeEmbed i - planeEmbed j) : ℝ) ≤
      (eVariationOn γ (Set.Icc u v)).toReal + 2 * δ :=
  (radius_le_distance ha ω i j).trans (InTube.dist_le hγ (ht i hi) (ht j hj))

theorem tube_radius (ha : 0 < a) (hγ : BoundedVariationOn γ (Set.Icc u v))
    (ht : ∀ i ∈ S, InTube γ u v δ (a • Sweep.position ω i)) {R k : ℕ}
    (hR : D ≤ a * R) (hk : (eVariationOn γ (Set.Icc u v)).toReal + 2 * δ ≤ k * D)
    {i j : PlaneSite} (hi : i ∈ S) (hj : j ∈ S) :
    latticeRadius (planeEmbed i - planeEmbed j) ≤ k * R := by
  have hh := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have h := (tube_diameter ha hγ ht hi hj).trans (hk.trans hh)
  rw [mul_left_comm (k : ℝ)] at h
  have hr := (mul_le_mul_iff_right₀ ha).mp h
  exact_mod_cast hr

/-- Every active label of the disjoint plane block denotes an original
plane insertion. -/
theorem planeBlock_point (hS : S ⊆ planeBox n) {i : ↥(box n)} (hi : i ∈ planeBlock hS)
    (ht : ∀ j ∈ S, InTube γ u v δ (a • Sweep.position ω j)) :
    InTube γ u v δ (point a ω i.val) := by
  obtain ⟨j, hj⟩ := (mem_planeBlock_iff hS i).mp hi
  rw [← hj, point_plane]
  exact ht _ j.property

/-- Each patch of the curve cover has strong mixing against the entire
far block in every real background field. -/
theorem Power.cover (p : Power) (hS : S ⊆ planeBox n) (ha : 0 < a) (hδ : 0 ≤ δ)
    (hD : 0 < D) (hsmall : 3 * (p.b : ℝ) * (δ + a) ≤ D)
    (hγ : BoundedVariationOn γ (Set.Icc u v))
    (ht : ∀ i ∈ S, InTube γ u v δ (a • Sweep.position ω i))
    (hfar : ∀ i ∈ planeBlock hS, ∀ j ∈ T, D ≤ a * (latticeRadius (j.val - i.val) : ℝ)) :
    ∃ (m : ℕ) (P : ℕ → Finset ↥(box n)),
      (m : ℝ) * (δ + a) ≤ (eVariationOn γ (Set.Icc u v)).toReal + (δ + a) ∧
      (∀ i ∈ Finset.range m, P i ⊆ planeBlock hS) ∧
      (∀ x ∈ planeBlock hS, ∃ i ∈ Finset.range m, x ∈ P i) ∧
      (∀ i ∈ Finset.range m, ∀ g, CrossRatioBound (blockWeight (Record.boxJ n) g (P i) T)
        (1 + p.C * (3 * (δ + a) / D) ^ p.α)) := by
  obtain ⟨m, P, hm, hp, hc, hdiam⟩ := curve_cover (planeBlock hS)
    (fun i => point a ω i.val) hγ (add_pos_of_nonneg_of_pos hδ ha)
    (fun _ hi => planeBlock_point hS hi ht)
  refine ⟨m, P, hm, hp, hc, ?_⟩
  intro i hi
  apply p.physical ha (le_add_of_nonneg_left hδ) hD hsmall _
    (fun j hj => hfar j (hp i hi hj))
  intro j hj k hk
  have hd := hdiam i hi k hk j hj
  obtain ⟨x, hx⟩ := (mem_planeBlock_iff hS j).mp (hp i hi hj)
  obtain ⟨y, hy⟩ := (mem_planeBlock_iff hS k).mp (hp i hi hk)
  rw [← hx, ← hy, point_plane, point_plane] at hd
  rw [← hx, ← hy]
  exact (radius_le_distance ha ω _ _).trans (hd.trans (by linarith))

end UniqueCFT.Narrow
end
