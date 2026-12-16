module

public import UniqueCFT.Lattice.ExternalField.ReportMass
public import UniqueCFT.Lattice.Contact.HitBand
import Mathlib.Tactic.Positivity

/-!
# One-surface estimate after local erasure

Use the same full field law at every patch. Local model and input
coordinates may depend on the patch. The bound is now expressed only
through the common report mass, on ordinary enlarged lattice cubes.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack
open IsingI.BoxHit (density)
open Erasure Contact Observation MeasureTheory

private theorem patch_complete {D : Finset Site} {o : Site} {r t R : ℕ} {m : ↥D}
    (hD : translate o (box R) ⊆ D) (hm : m ∈ surface D o t) (ht : t + r ≤ R) :
    translate m.val (box r) ⊆ D := by
  intro x hx
  apply hD
  rw [mem_cube]
  have he := radius_triangle x m.val o
  rw [mem_surface.mp hm] at he
  have := mem_cube.mp hx
  omega

/-- One surface bound in volume units. The number `a` fixes the minimum
separation in units of `s`, while `b` fixes the erased window radius. -/
theorem exists_mean_bandCost_le_report (ν : CriticalState) (k : ℕ) (hk : 0 < k)
    {L p : ℝ} (hL : 2 ≤ L) (hp : 1 < p) :
    ∃ (a b q : ℕ) (τ A : ℝ), 1 ≤ a ∧ 1 ≤ q ∧ 4 * q ≤ b ∧ 0 < τ ∧ 0 < A ∧
    ∀ (D : Finset Site) (o : Site) (μ : Measure (↥D → ℝ)) [IsFiniteMeasure μ]
      (r t R d s : ℕ), 0 < s → a * s ≤ d → r + d + b * s ≤ t → t + b * s + d ≤ R →
      R ≤ k * d → translate o (box R) ⊆ D →
    ∀ P : Finset ↥D, SurfaceNet D o t s P →
      (∀ m ∈ P, Gibbs.LocalReport ν D μ (surface D o r) m (b * s) L τ p) →
      (∫ g, bandCost D o r R g ∂μ) ≤ A * Real.sqrt (density ν R / density ν s) *
        ∑ m ∈ P, (∑ x ∈ inside D m.val (3 * q * s), reportMass ν o r R d s μ x) ^
          (rate p ^ 4) := by
  obtain ⟨a, C, ha, hC, hhit⟩ := exists_mean_bandCost_le_hit ν k hk
  obtain ⟨b, q, τ, Y, hq, hb, hτ, hY, hpatch⟩ := exists_patch_bound ν hL hp
  refine ⟨a, b, q, τ, C * Y, ha, hq, hb, hτ, mul_pos hC hY, ?_⟩
  intro D o μ _ r t R d s hs hd hi ho hR hD P hP htest
  have hd' := (Nat.mul_pos ha hs).trans_le hd
  have hdR : d ≤ R - t := by omega
  have hu := hhit D o μ r t R s (by omega) hs (hd.trans hdR)
    (hR.trans (Nat.mul_le_mul_left _ hdR)) P hP
  refine hu.trans ?_
  conv_rhs => rw [mul_right_comm C Y, mul_assoc, Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro m hm
  have hm' := hP.subset hm
  have hwin := patch_complete hD hm' (show t + b * s ≤ R by omega)
  refine (hpatch D o r t s μ m hs hm' (by omega) hwin (htest m hm)).trans ?_
  apply mul_le_mul_of_nonneg_left _ hY.le
  refine Real.rpow_le_rpow ?_
    (receiver_sum_le_reportMass ν o r R d s μ hm' hb hd' hi ho hwin)
    (pow_nonneg (rate_pos hp).le _)
  exact Finset.sum_nonneg fun _ _ =>
    div_nonneg (fieldHit_nonneg _ _ _ _) (by unfold volumeScale; positivity)

end UniqueCFT.Mixing
end
