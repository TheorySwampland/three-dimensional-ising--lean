module

public import UniqueCFT.Lattice.Narrow.Plane
public import UniqueCFT.Lattice.Narrow.Cost
public import UniqueCFT.Lattice.Mixing.GermBox
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! A single finite covering of a time-zero record works in every enclosing
box. This uniform version permits the limit in the background odds bound
to be taken after the physical labels have been fixed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Entropy UniqueCFT.Mixing

variable {a δ D u v : ℝ} {γ : ℝ → ℂ} {ω : Circle × ℂ} {S T : Finset Site}

theorem radius_le_distance_of_plane (ha : 0 < a) (ω : Circle × ℂ)
    {i j : Site} (hi : i 0 = 0) (hj : j 0 = 0) :
    a * (latticeRadius (i - j) : ℝ) ≤ dist (point a ω i) (point a ω j) := by
  have he (x : Site) (hx : x 0 = 0) : planeEmbed ![x 1, x 2] = x := by
    funext k
    fin_cases k
    · exact hx.symm
    · rfl
    · rfl
  have h := radius_le_distance ha ω ![i 1, i 2] ![j 1, j 2]
  rw [he i hi, he j hj] at h
  exact h

/-- One index family covers the plane sites of the infinite lattice.
Each patch has the same cross ratio bound in every finite free box,
including boxes that truncate the patch or the distant bulk support. -/
theorem Power.bulk_cover (p : Power) (ha : 0 < a) (hδ : 0 ≤ δ) (hD : 0 < D)
    (hsmall : 3 * (p.b : ℝ) * (δ + a) ≤ D) (hγ : BoundedVariationOn γ (Set.Icc u v))
    (hs : ∀ i ∈ S, i 0 = 0)
    (ht : ∀ i ∈ S, InTube γ u v δ (point a ω i))
    (hfar : ∀ i ∈ S, ∀ j ∈ T, D ≤ a * (latticeRadius (j - i) : ℝ)) :
    ∃ (m : ℕ) (P : ℕ → Finset Site),
      (m : ℝ) * (δ + a) ≤ (eVariationOn γ (Set.Icc u v)).toReal + (δ + a) ∧
      (∀ i ∈ Finset.range m, P i ⊆ S) ∧
      (∀ x ∈ S, ∃ i ∈ Finset.range m, x ∈ P i) ∧
      (∀ i ∈ Finset.range m, ∀ N : ℕ, ∀ g,
        CrossRatioBound (blockWeight (Record.boxJ N) g (boxFragment N (P i)) (boxFragment N T))
          (1 + p.C * (3 * (δ + a) / D) ^ p.α)) := by
  obtain ⟨m, P, hm, hp, hc, hd⟩ := curve_cover S (point a ω) hγ
    (add_pos_of_nonneg_of_pos hδ ha) ht
  refine ⟨m, P, hm, hp, hc, ?_⟩
  intro i hi N
  apply p.physical ha (le_add_of_nonneg_left hδ) hD hsmall _
    (fun j hj k hk => hfar _ (hp _ hi (mem_boxFragment.mp hj)) _ (mem_boxFragment.mp hk))
  intro j hj k hk
  have hj' := mem_boxFragment.mp hj
  have hk' := mem_boxFragment.mp hk
  exact (radius_le_distance_of_plane ha ω (hs _ (hp _ hi hk')) (hs _ (hp _ hi hj'))).trans
    ((hd i hi _ hk' _ hj').trans (by linarith))

end UniqueCFT.Narrow
end
