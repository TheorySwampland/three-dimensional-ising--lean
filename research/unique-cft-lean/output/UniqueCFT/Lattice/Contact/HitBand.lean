module

public import UniqueCFT.Lattice.Contact.HitLocal
public import UniqueCFT.Lattice.ExternalField.ReportSet

/-! A per-patch estimate for a fixed distribution of the full field.
The constants are selected before the band, patch, and field distribution. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open MeasureTheory Erasure Contact Overlap Observation
open Observation.Gibbs

/-- Conditional-density and overlap bounds, the two-layer contact
comparison, and the fourth moment combine into one power estimate for
a physical patch of a lattice surface. -/
theorem exists_patch_bound (ν : CriticalState) {L p : ℝ} (hL : 2 ≤ L) (hp : 1 < p) :
    ∃ (b q : ℕ) (d A : ℝ), 1 ≤ q ∧ 4 * q ≤ b ∧ 0 < d ∧ 0 < A ∧
      ∀ (D : Finset Site) (o : Site) (r t s : ℕ) (μ : Measure (↥D → ℝ)) (m : ↥D),
      0 < s → m ∈ surface D o t → r + b * s < t →
      translate m.val (box (b * s)) ⊆ D →
      LocalReport ν D μ (surface D o r) m (b * s) L d p →
      fieldHit (bandGraph D o r) none (bandLaw o r μ) (patchTarget D o r t s m) ≤
        A * (∑ i ∈ receiver (contractVertex (surface D o r) ∘ gridSite m) m.val q s,
          fieldHit (bandGraph D o r) none (bandLaw o r μ) {i} / volumeScale ν s) ^
            (rate p ^ 4) := by
  obtain ⟨b, q, C, K, hq, hb, hC, hK, hm, h4⟩ := exists_hit_window ν
  obtain ⟨Y, hY, harm⟩ := exists_arm_error ν
  obtain ⟨d, hd, hsmall⟩ := exists_dose_threshold ν (by linarith : 0 < L) (erasureTolerance_pos hp)
  let M := max (erasureCost p Y (momentCost (4 * p) Y)) K
  have hm' : 0 < M := zero_lt_one.trans_le (hK.trans (le_max_right _ _))
  have hc : 0 < C := zero_lt_one.trans_le hC
  refine ⟨b, q, d, M^2 * (C * M^2), hq, hb, hd, by positivity, ?_⟩
  intro D o r t s μ m hs ht hr hD hreport
  exact hreport.hit hsmall hp hL hY.le harm hb hC hm h4 hs hD
    (gridSite_away_surface ht hr hD) (patchTarget_subset_window D o r t s m)

end UniqueCFT.Mixing
end
