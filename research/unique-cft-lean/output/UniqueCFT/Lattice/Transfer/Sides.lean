module

public import UniqueCFT.Lattice.Transfer.Clearance
import Mathlib.Tactic.Linarith

/-!
# Recovering a limiting vector from a finite plane record

The clearance is fixed before taking a two-sided approximation. This
keeps the Doeblin constant independent of the accuracy of that approximation.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Narrow.Germ

open MeasureTheory Filter Bornology Entropy Entropy.Kosaki Mixing Transfer
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {d : ℝ} {a δ : ℕ → ℝ} {U Γ : Set ℂ}
    {S A : ℕ → Finset Site} {B : ℕ → ℕ → Finset Site}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℕ → Ω → SpinConfiguration}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : E →ₗᵢ[ℝ] Lp ℝ 2 P}
    {N : Submodule ℝ E}

/-- Eventual approximation on the coupling by arbitrary finite tests
supported in the indicated physical region. -/
def BulkApprox (a : ℕ → ℝ) (σ : ℕ → Ω → SpinConfiguration) (V : Set Space)
    (x : Lp ℝ 2 P) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∃ (T : Finset Site) (F : SpinConfiguration → ℝ) (u : Lp ℝ 2 P),
      (∀ i ∈ T, latticePoint (a n) i ∈ V) ∧ SpinLocal T F ∧
      (u =ᵐ[P] fun ω => F (σ n ω)) ∧ dist u x ≤ ε

def upper (U : Set ℂ) (d : ℝ) : Set Space :=
  {x | 0 ≤ x 0 ∧ x ∈ Metric.thickening (d / 2) (lift '' U)}

def lower : Set Space := {x | x 0 ≤ 0}

variable [IsProbabilityMeasure P]

theorem recovery_of_sides (ha : IsVanishingMesh a)
    (hσ : ∀ n, MeasurePreserving (σ n) P ν.val.toMeasure)
    (hU : IsBounded U) (hd : 0 < d)
    (hc : ∀ᶠ n in atTop, Covered U (a n) d (A n))
    (hs : ∀ b ∈ N, BulkApprox a σ (upper U d) (J b) ∧ BulkApprox a σ lower (J b)) :
    GermRecovery J N (fun n => spinSpace (hσ n) (A n)) := by
  obtain ⟨k, hk, hratio⟩ := exists_clearance_ratio hU hd
  obtain ⟨b, C, _, hC, hg⟩ := exists_germ_mean ν k hk
  apply germ_recovery_of_two_sides
  intro x hx
  obtain ⟨hu, hl⟩ := hs x hx
  refine ⟨C, zero_le_one.trans hC, ?_⟩
  intro η hη
  filter_upwards [hu η hη, hl η hη, hc,
    ha.2.eventually_le_const (show 0 < d / 64 by positivity),
    (gap_diverges ha hd).eventually (eventually_ge_atTop b)] with n hp hm hn hsmall hgap
  obtain ⟨T, F, f, ht, lf, hf, h₁⟩ := hp
  obtain ⟨R, G, g, hr, lg, he, h₂⟩ := hm
  have hpos := ha.1 n
  have hT (i) (hi : i ∈ T) : 0 ≤ i 0 := by
    have hp : 0 ≤ a n * (i 0 : ℝ) := (ht i hi).1
    exact_mod_cast (nonneg_of_mul_nonneg_right hp hpos)
  have hR (i) (hi : i ∈ R) : i 0 ≤ 0 := by
    have hp : a n * (i 0 : ℝ) ≤ 0 := hr i hi
    exact_mod_cast (nonpos_of_mul_nonpos_right hp hpos)
  have h := hg 0 _ hgap T (A n) R hT hn.1 hR
    (fun i hi => hratio hpos hsmall i (ht i hi).2)
    (fun i hi => hn.clearance hpos hd (ht i hi).2) F G lf lg
  let Q := spinSpace (hσ n) (A n)
  refine ⟨f, g, Q.starProjection f, h₁, h₂, Q.starProjection_apply_mem f, ?_⟩
  have hq := spin_projection_predicts (hσ n) (A n) lf hf
  rw [dist_sq_of_sample (hσ n) (Reads.measurable lf) (Reads.measurable lg) hf he,
    dist_sq_of_sample (hσ n) (Reads.measurable lf)
      (Reads.measurable (recordPrediction_local ν.val T (A n) F)) hf hq]
  exact h

theorem recovery_of_windows (ha : IsVanishingMesh a) (hδ : IsVanishingMesh δ)
    (hσ : ∀ n, MeasurePreserving (σ n) P ν.val.toMeasure)
    (hU : IsBounded U) (hΓ : CurveCover Γ) (hsub : Γ ⊆ U)
    (hB : ThinExtension a δ Γ S B)
    {r : ℕ → ℝ} (hr : ∀ k, 0 < r k)
    (hc : ∀ k, ∀ᶠ n in atTop, Covered U (a n) (r k) (B k n))
    (hs : ∀ k, ∀ b ∈ N, BulkApprox a σ (upper U (r k)) (J b) ∧
      BulkApprox a σ lower (J b))
    (hd : Dense (remote a σ U J)) :
    GermRecovery J N (fun n => spinSpace (hσ n) (S n)) :=
  germ_recovery_of_band hd (band_approximation ha hδ hσ hΓ hsub hB)
    (fun k => recovery_of_sides ha hσ hU (hr k) (hc k) (hs k))

end UniqueCFT.Narrow.Germ
end
