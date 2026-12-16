module

public import UniqueCFT.Lattice.Contact.Grid
public import UniqueCFT.Lattice.Contact.Volume
public import UniqueCFT.Lattice.Contact.Lipschitz

/-! Versions on the original finite lattice, stated without a choice
of site map or any assumptions on the geometry outside the buffer. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid DSS
open IsingI Harnack BoxHit

/-- Spatial Lipschitz control of the magnetization, on every parity
class of the half cube and in an arbitrary signed exterior field. -/
theorem exists_grid_lipschitz (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : Finset Site) (o : Site) (t : ℕ), 0 < t →
      translate o (box t) ⊆ T → ∀ h : ↥T → ℝ, Wiring.Beyond o t h →
      ∀ x y : ↥T, latticeRadius (x.val - o) ≤ t / 2 →
        latticeRadius (y.val - o) ≤ t / 2 → SameParity x.val y.val →
      |mean (coupling (graph T)) h x - mean (coupling (graph T)) h y| ≤
        C * Real.sqrt (density ν t) * (latticeRadius (x.val - y.val) : ℝ) / (t : ℝ) := by
  obtain ⟨C, hC, hl⟩ := exists_lipschitz_mean.{0} ν
  refine ⟨C, hC, fun T o t ht hT h hh x y hx hy hp => ?_⟩
  have he (i : ↥T) : gridSite x i.val = i := by
    rw [gridSite, dite_eq_left i.property]
  have hz (z : Site) (hz : latticeRadius (z - o) < t) : h (gridSite x z) = 0 :=
    hh _ (by rwa [gridSite_val x hT z hz.le])
  simpa only [he] using hl ht (intact_grid x hT) hz hx hy hp

/-- The total unperturbed correlation on an even cube controls the
response to pinning any set in the small ordinary cube. -/
theorem exists_grid_contact (ν : CriticalState) :
    ∃ K D : ℕ, ∃ C : ℝ, 1 ≤ D ∧ 4 * D ≤ K ∧ 0 < C ∧
      ∀ (T : Finset Site) (o : Site) (s : ℕ) (x : ↥T), 0 < s →
        translate o (box (K * s)) ⊆ T → K * s < latticeRadius (x.val - o) →
        ∀ S : Finset ↥T, (∀ y ∈ S, latticeRadius (y.val - o) ≤ s) →
        plusMean (coupling (graph T)) S x ≤ C / volumeScale ν s *
          ∑ i ∈ evenCube o (3 * (D * s)), G T x.val i := by
  obtain ⟨K, D, C, hD, hK, hC, m⟩ := exists_mean_bound.{0} ν
  refine ⟨K, D, C, hD, hK, hC, fun T o s x hs hT hx S hS => ?_⟩
  have hp (v : ↥T) (hv : v ∈ S) :
      ∃ i, latticeRadius (i - o) ≤ s ∧ gridSite x i = v :=
    ⟨v.val, hS v hv, by rw [gridSite, dite_eq_left v.property]⟩
  refine (m.plus (coupling_nonneg _) hs (intact_grid x hT)
    (Outside.of_grid (gridSite_val x hT) hx) hp).trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := mem_cube.mp (Finset.mem_filter.mp hi).1
  have h₁ := Nat.mul_le_mul_right s hK
  rw [Nat.mul_assoc] at h₁
  rw [grid_correlation, gridSite_val x hT i (by omega)]

end UniqueCFT.Contact
end
