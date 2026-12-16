module

public import UniqueCFT.Lattice.ExternalField.SurfaceMean
public import UniqueCFT.Lattice.ExternalField.SurfacePower
public import UniqueCFT.Lattice.ExternalField.BulkReport
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-!
# A power estimate on the mean log cross ratio of one band

The assumptions describe finite-dimensional local and bulk reports
for the same field law, the geometry of the surfaces, and a density
ratio. No per-signal bound on the local erasure error is needed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.BoxHit (density)
open Erasure Observation MeasureTheory

/-- The exponent is negative whenever the loss from the erasure step
is strictly smaller than the gain in the density ratio. All constants
are chosen before the ambient graph and the report distribution. -/
theorem exists_band_power (ν : CriticalState) (k : ℕ) (hk : 0 < k)
    {L p : ℝ} (hL : 2 ≤ L) (hp : 1 < p) :
    ∃ (a b : ℕ) (τ : ℝ), 1 ≤ a ∧ 1 ≤ b ∧ 0 < τ ∧
    ∀ κ δ A : ℝ, 0 < κ → 0 < δ → 0 ≤ A → ∃ C : ℝ, 0 < C ∧
    ∀ (D : Finset Site) (o : Site) (μ : Measure (↥D → ℝ)) [IsFiniteMeasure μ]
      (r R d s K : ℕ) (I : Finset ℕ) (α : ℝ),
      0 < s → a * s ≤ d → r < R → R ≤ k * d → R ≤ K * s → translate o (box R) ⊆ D →
      κ * (K : ℝ) ≤ I.card → I.card ≤ K →
      (∀ t ∈ I, r + d + b * s ≤ t) → (∀ t ∈ I, t + b * s + d ≤ R) →
      (∀ t ∈ I, ∀ u ∈ I, t < u → t + s < u) →
      (∀ t ∈ I, ∀ m ∈ surface D o t,
        Gibbs.LocalReport ν D μ (surface D o r) m (b * s) L τ p) →
      BulkReport ν D μ o r R d s δ →
      Real.sqrt (density ν R / density ν s) ≤ A * (K : ℝ) ^ (-α) →
      (∫ g, bandCost D o r R g ∂μ) ≤
        C * (K : ℝ) ^ (1 / 2 - α + 3 * (1 - rate p ^ 4) / 2) := by
  obtain ⟨a, b, q, τ, Y, ha, hq, hb, hτ, hY, hlocal⟩ :=
    exists_mean_bandCost_le_report ν k hk hL hp
  obtain ⟨c, _, hbulk'⟩ := exists_reportMass_bound ν k hk
  refine ⟨max a c, b, τ, ha.trans (le_max_left _ _), by omega, hτ, ?_⟩
  intro κ δ A hκ hδ hA
  obtain ⟨B, hB, hglobal⟩ := hbulk' δ hδ
  let η := rate p ^ 4
  let C := Y * A / κ * (810 : ℝ) ^ (1 - η) * ((2 * ((3 * q : ℕ) : ℝ) + 1) ^ 3 * B) ^ η
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro D o μ _ r R d s K I α hs hd hr hR hK hD hcount hsize hi ho hgap htest hbulk hratio
  have had := (Nat.mul_le_mul_right s (le_max_left a c)).trans hd
  have hcd := ((Nat.le_mul_of_pos_right c hs).trans
    (Nat.mul_le_mul_right s (le_max_right a c))).trans hd
  have hK' : 1 ≤ K := by
    by_contra! hn
    have he : K = 0 := by omega
    rw [he, zero_mul] at hK
    omega
  have ht (t : ℕ) (h : t ∈ I) : t ≤ K * s := by
    have := ho t h
    omega
  choose P hP using fun t => exists_surfaceNet D o t s
  have hh := hglobal D o r R d s K μ hcd (hr.le.trans hR) hs (by omega) hK hbulk
  have hn : 0 ≤ ∫ g, bandCost D o r R g ∂μ := integral_nonneg (fun g => bandCost_nonneg o hr g)
  have hη : 0 ≤ η := pow_nonneg (rate_pos hp).le _
  have hη' : η ≤ 1 := pow_le_one₀ (rate_pos hp).le (rate_lt_one hp).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 1 C) (Real.rpow_nonneg
    (Nat.cast_nonneg K) _))
  apply surface_mean_power (3 * q) hK' hκ hcount hsize (fun t _ => hP t) ht hgap hη hη'
    (mul_nonneg hY.le hA) hB (reportMass_nonneg ν o r R d s μ) hh hn
  intro t hit
  have ht' := hlocal D o μ r t R d s hs had (hi t hit) (ho t hit) hR hD (P t) (hP t)
    (fun m hm => htest t hit m ((hP t).subset hm))
  refine ht'.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hratio hY.le
  · exact Finset.sum_nonneg fun m _ => Real.rpow_nonneg
      (Finset.sum_nonneg fun x _ => reportMass_nonneg ν o r R d s μ x) _

end UniqueCFT.Mixing
end
