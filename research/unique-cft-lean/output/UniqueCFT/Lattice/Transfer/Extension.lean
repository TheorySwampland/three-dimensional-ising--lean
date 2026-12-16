module

public import UniqueCFT.Lattice.Transfer.Sides
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Linarith

/-!
# Canonical finite extensions of a closed planar region

The original records may include or omit any boundary sites and may
discard an additional shrinking strip near a finite-length seam.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Narrow.Germ

open Filter Bornology Metric Entropy
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Topology

variable {U Γ : Set ℂ} {a d : ℝ} {x : Site}

theorem plane_finite (hU : IsBounded U) (ha : 0 < a) :
    {x : Site | x 0 = 0 ∧ planePoint a x ∈ U}.Finite := by
  obtain ⟨R, hR⟩ := hU.exists_norm_le
  refine (box ⌈R / a⌉₊).finite_toSet.subset ?_
  intro i hi
  apply mem_box_iff_latticeRadius_le.mpr
  have ht := (lift_norm (planePoint a i)).trans (hR _ hi.2)
  rw [lift_planePoint a hi.1, point_radius ha] at ht
  exact (Nat.cast_le (α := ℝ)).mp (((le_div_iff₀' ha).mpr ht).trans (Nat.le_ceil _))

def planeRecord (hU : IsBounded U) (ha : 0 < a) : Finset Site :=
  (plane_finite hU ha).toFinset

theorem mem_planeRecord (hU : IsBounded U) (ha : 0 < a) :
    x ∈ planeRecord hU ha ↔ x 0 = 0 ∧ planePoint a x ∈ U :=
  (plane_finite hU ha).mem_toFinset

theorem dist_of_lift (z w : ℂ) : dist z w ≤ 2 * dist (lift z) (lift w) := by
  obtain ⟨h₁, h₂⟩ := (dist_lift_le (dist_nonneg (x := lift z) (y := lift w))).mp le_rfl
  rw [dist_eq_norm z w, two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add h₁ h₂)

theorem planeRecord_covered (hU : IsBounded U) (ha : 0 < a) (d : ℝ) :
    Covered U a (d / 2) (planeRecord (U := thickening d U) hU.thickening ha) := by
  refine ⟨fun _ hx => ((mem_planeRecord _ _).mp hx).1, ?_⟩
  intro y hy hm
  obtain ⟨_, ⟨z, hz, rfl⟩, hd⟩ := mem_thickening_iff.mp hm
  have h := dist_of_lift (planePoint a y) z
  rw [lift_planePoint a hy] at h
  exact (mem_planeRecord _ _).mpr ⟨hy, mem_thickening_iff.mpr ⟨z, hz, by linarith⟩⟩

theorem near_frontier (hU : IsClosed U) {z : ℂ} (hz : z ∉ U)
    (ht : z ∈ thickening d U) : z ∈ thickening d (frontier U) := by
  obtain ⟨w, hw, hd⟩ := mem_thickening_iff.mp ht
  by_contra hn
  have hball : ball z d ⊆ Uᶜ := by
    apply (convex_ball z d).isPreconnected.subset_of_closure_inter_subset
      hU.isOpen_compl ⟨z, mem_ball_self (dist_nonneg.trans_lt hd), hz⟩
    rintro t ⟨h₁, h₂⟩
    by_contra he
    have hf : t ∈ frontier Uᶜ := by
      rw [hU.isOpen_compl.frontier_eq]
      exact ⟨h₁, he⟩
    rw [frontier_compl] at hf
    exact hn (mem_thickening_iff.mpr ⟨t, hf, by rwa [dist_comm]⟩)
  exact hball (mem_ball.mpr ((dist_comm _ _).trans_lt hd)) hw

variable {a δ : ℕ → ℝ} {S : ℕ → Finset Site}

/-- A mesh approximation requiring no convention at a seam. -/
structure Tracks (a : ℕ → ℝ) (U Γ : Set ℂ) (S : ℕ → Finset Site) : Prop where
  plane : ∀ᶠ n in atTop, ∀ x ∈ S n, x 0 = 0
  inside : ∀ᶠ n in atTop, ∀ x ∈ S n, planePoint (a n) x ∈ U
  fills : ∀ d : ℝ, 0 < d → ∀ᶠ n in atTop, ∀ x : Site,
    x 0 = 0 → planePoint (a n) x ∈ U → planePoint (a n) x ∉ thickening d Γ → x ∈ S n

theorem tracks_planeRecord (hU : IsBounded U) (ha : IsVanishingMesh a) (Γ : Set ℂ) :
    Tracks a U Γ (fun n => planeRecord hU (ha.1 n)) where
  plane := Eventually.of_forall fun _ _ hx => ((mem_planeRecord _ _).mp hx).1
  inside := Eventually.of_forall fun _ _ hx => ((mem_planeRecord _ _).mp hx).2
  fills _ _ := Eventually.of_forall fun _ _ hx hy _ => (mem_planeRecord _ _).mpr ⟨hx, hy⟩

theorem Tracks.extension (h : Tracks a U Γ S) (hU : IsBounded U) (hc : IsClosed U)
    (hf : frontier U ⊆ Γ) (ha : IsVanishingMesh a) (hδ : IsVanishingMesh δ) :
    ThinExtension a δ Γ S
      (fun k n => planeRecord (U := thickening (δ k) U) hU.thickening (ha.1 n)) := by
  intro k
  filter_upwards [h.plane, h.inside, h.fills _ (hδ.1 k)] with n hp hi hs
  constructor
  · exact fun x hx => (mem_planeRecord _ _).mpr
      ⟨hp x hx, self_subset_thickening (hδ.1 k) _ (hi x hx)⟩
  intro x hx
  obtain ⟨hx, hn⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hp, ht⟩ := (mem_planeRecord _ _).mp hx
  refine ⟨hp, ?_⟩
  by_cases hm : planePoint (a n) x ∈ U
  · exact of_not_not fun he => hn (hs x hp hm he)
  exact thickening_subset_of_subset _ hf (near_frontier hc hm ht)

end UniqueCFT.Narrow.Germ
end
