module

public import UniqueCFT.Lattice.ExternalField.ReportSet

/-!
# Report mass in the original coordinates

Extend the normalized single-site hit mass by zero off the even
reporting set. The local receivers on the wired graph are now bounded
by sums of this one nonnegative weight on ordinary lattice cubes.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Contact Erasure MeasureTheory

variable {D : Finset Site} (ν : CriticalState) (o : Site) (r R d s : ℕ) (μ : Measure (↥D → ℝ))

/-- Mean terminal hit mass in volume units, restricted to reporting sites. -/
def reportMass (x : ↥D) : ℝ :=
  if x ∈ reportSet D o r R d then
    fieldHit (bandGraph D o r) none (bandLaw o r μ) {some x} / volumeScale ν s else 0

private theorem volume_unit_nonneg (s : ℕ) : 0 ≤ volumeScale ν s :=
  mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.sqrt_nonneg _)

theorem reportMass_nonneg (x : ↥D) : 0 ≤ reportMass ν o r R d s μ x := by
  unfold reportMass
  split
  · exact div_nonneg (fieldHit_nonneg _ _ _ _) (volume_unit_nonneg ν s)
  · exact le_rfl

theorem reportMass_sum :
    (∑ x, reportMass ν o r R d s μ x) =
      ∑ i ∈ (reportSet D o r R d).image Option.some,
        fieldHit (bandGraph D o r) none (bandLaw o r μ) {i} / volumeScale ν s := by
  rw [Finset.sum_image (fun _ _ _ _ he => Option.some.inj he)]
  simp only [reportMass, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem receiver_sum_le_reportMass {p : ↥D} {t q b : ℕ}
    (hp : p ∈ surface D o t) (hb : 4 * q ≤ b)
    (hd : 0 < d) (hi : r + d + b * s ≤ t) (ho : t + b * s + d ≤ R)
    (hD : translate p.val (box (b * s)) ⊆ D) :
    (∑ i ∈ receiver (contractVertex (surface D o r) ∘ gridSite p) p.val q s,
      fieldHit (bandGraph D o r) none (bandLaw o r μ) {i} / volumeScale ν s) ≤
      ∑ x ∈ inside D p.val (3 * q * s), reportMass ν o r R d s μ x := by
  have hs := receiver_subset_reportSet hp hb hd hi ho hD
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs ?_).trans_eq ?_
  · exact fun _ _ _ => div_nonneg (fieldHit_nonneg _ _ _ _) (volume_unit_nonneg ν s)
  · rw [Finset.sum_image (fun _ _ _ _ he => Option.some.inj he), Finset.sum_filter]
    rfl

end UniqueCFT.Mixing
end
