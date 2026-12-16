module

public import UniqueCFT.Lattice.Mirror.Mixing
public import UniqueCFT.Observation.CellCovariance
import Mathlib.Tactic.Positivity

/-!
# Mixing bounds for the critical spin law

The two possible exponents of the mirror gain share a common separation
factor and constant. These are chosen before the supports and readings.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT

open MeasureTheory ProbabilityTheory

theorem Observation.MixingBound.mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F H : Ω → ℝ} {a b : ℝ} (h : Observation.MixingBound μ F H a) (hab : a ≤ b) :
    Observation.MixingBound μ F H b :=
  h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab
    (integral_nonneg fun _ => abs_nonneg _)) (integral_nonneg fun _ => abs_nonneg _))

namespace Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.BoxHit (density density_pos)
open Observation (MixingBound)

lemma spin_mixing_iff (ν : CriticalState) {S T : Finset Site}
    {F H : SpinConfiguration → ℝ} (lf : SpinLocal S F) (lh : SpinLocal T H) (C : ℝ) :
    MixingBound ν.val.toMeasure F H C ↔
      |(∫ σ, F σ * H σ ∂ν.val.toMeasure) -
        (∫ σ, F σ ∂ν.val.toMeasure) * (∫ σ, H σ ∂ν.val.toMeasure)| ≤
        C * (∫ σ, |F σ| ∂ν.val.toMeasure) * (∫ σ, |H σ| ∂ν.val.toMeasure) := by
  rw [MixingBound, covariance_eq_sub (lf.memLp_two ν.val) (lh.memLp_two ν.val)]
  rfl

/-- The integer-radius form of the exterior estimate. -/
theorem exists_measure_exterior (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 2 ≤ b ∧ 0 < C ∧
      ∀ (o : Site) (r R : ℕ), 0 < r → b * r ≤ R →
      ∀ S T : Finset Site, (∀ x ∈ S, latticeRadius (x - o) ≤ r) →
        (∀ x ∈ T, R ≤ latticeRadius (x - o)) →
      ∀ F H : SpinConfiguration → ℝ, SpinLocal S F → SpinLocal T H →
        (∀ σ, F (fun x => !σ x) = F σ) → ∀ j : ℝ,
        (j = 0 ∨ (j = 1 ∧ ∃ i, ∀ σ, F (σ ∘ siteReflection o i) = -F σ)) →
        MixingBound ν.val.toMeasure F H
          (C * ((r : ℝ) / R) ^ j * (density ν R / density ν r)) := by
  obtain ⟨a, A, ha, hA, he⟩ := exists_even_exterior ν
  obtain ⟨b, B, hb, _, hm⟩ := exists_even_odd_exterior ν
  refine ⟨max a b, max A B, ha.trans (le_max_left _ _), hA.trans_le (le_max_left _ _), ?_⟩
  intro o r R hr hR S T hs ht F H lf lh ef j hj
  have ha' := (Nat.mul_le_mul_right r (le_max_left a b)).trans hR
  have hb' := (Nat.mul_le_mul_right r (le_max_right a b)).trans hR
  have hR' := (Nat.mul_pos (show 0 < a by omega) hr).trans_le ha'
  have hd := div_nonneg (density_pos ν hR').le (density_pos ν hr).le
  rcases hj with rfl | ⟨rfl, i, ho⟩
  · rw [Real.rpow_zero, mul_one]
    exact ((spin_mixing_iff ν lf lh _).mpr (he o r R hr ha' S T hs ht F H lf lh ef)).mono
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hd)
  · rw [Real.rpow_one]
    have h : MixingBound ν.val.toMeasure F H
        (B * ((r : ℝ) / R) * (density ν R / density ν r)) := by
      rw [spin_mixing_iff ν lf lh, lf.integral_mirror_odd ν ho, zero_mul, sub_zero]
      exact hm o r R hr hb' i S T hs ht F H lf lh ho ef
    exact h.mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hd)

/-- The integer-radius form of the two-cube estimate. -/
theorem exists_measure_boxes (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 2 ≤ b ∧ 0 < C ∧
      ∀ (o p : Site) (r l R : ℕ), 0 < r → 0 < l →
      b * r ≤ R → b * l ≤ R → 2 * R ≤ latticeRadius (p - o) →
      ∀ S T : Finset Site, (∀ x ∈ S, latticeRadius (x - o) ≤ r) →
        (∀ x ∈ T, latticeRadius (x - p) ≤ l) →
      ∀ F H : SpinConfiguration → ℝ, SpinLocal S F → SpinLocal T H →
        (∀ σ, F (fun x => !σ x) = F σ) → (∀ σ, H (fun x => !σ x) = H σ) → ∀ j : ℝ,
        (j = 0 ∨ (j = 1 ∧ ∃ i, ∀ σ, F (σ ∘ siteReflection o i) = -F σ)) →
        MixingBound ν.val.toMeasure F H
          (C * ((r : ℝ) / R) ^ j * (density ν R / density ν r) * (density ν R / density ν l)) := by
  obtain ⟨a, A, ha, hA, he⟩ := exists_even_boxes ν
  obtain ⟨b, B, hb, _, hm⟩ := exists_even_odd_boxes ν
  refine ⟨max a b, max A B, ha.trans (le_max_left _ _), hA.trans_le (le_max_left _ _), ?_⟩
  intro o p r l R hr hl hR hL hsep S T hs ht F H lf lh ef eh j hj
  have ha' := (Nat.mul_le_mul_right r (le_max_left a b)).trans hR
  have hb' := (Nat.mul_le_mul_right r (le_max_right a b)).trans hR
  have ha'' := (Nat.mul_le_mul_right l (le_max_left a b)).trans hL
  have hb'' := (Nat.mul_le_mul_right l (le_max_right a b)).trans hL
  have hR' := (Nat.mul_pos (show 0 < a by omega) hr).trans_le ha'
  have hd := div_nonneg (density_pos ν hR').le (density_pos ν hr).le
  have hd' := div_nonneg (density_pos ν hR').le (density_pos ν hl).le
  rcases hj with rfl | ⟨rfl, i, ho⟩
  · rw [Real.rpow_zero, mul_one]
    have h := he o p r l R hr hl ha' ha'' hsep S T hs ht F H lf lh ef eh
    exact ((spin_mixing_iff ν lf lh _).mpr h).mono
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hd) hd')
  · rw [Real.rpow_one]
    have h : MixingBound ν.val.toMeasure F H
        (B * ((r : ℝ) / R) * (density ν R / density ν r) * (density ν R / density ν l)) := by
      rw [spin_mixing_iff ν lf lh, lf.integral_mirror_odd ν ho, zero_mul, sub_zero]
      exact hm o p r l R hr hl hb' hb'' hsep i S T hs ht F H lf lh ho ef eh
    exact h.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hd) hd')

end Mixing
end UniqueCFT

end
