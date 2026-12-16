module

public import UniqueCFT.Lattice.Mixing.Parity
public import UniqueCFT.Lattice.ExternalField.Critical

/-!
# Arbitrary first readings

Without spin parity the exterior estimate uses one square root of the
density ratio. When the second reading is even, global spin symmetry
restores the entire even gain at the first end, also in the mirror channel.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Filter Observation IsingI.Harnack
open IsingI.BoxHit (density density_pos)

theorem exists_unrestricted_exterior (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 2 ≤ b ∧ 0 < C ∧
      ∀ (o : Site) (r R : ℕ), 0 < r → b * r ≤ R →
      ∀ S T : Finset Site, (∀ x ∈ S, latticeRadius (x - o) ≤ r) →
        (∀ x ∈ T, R ≤ latticeRadius (x - o)) →
      ∀ F H : SpinConfiguration → ℝ, SpinLocal S F → SpinLocal T H → ∀ j : ℝ,
        (j = 0 ∨ (j = 1 ∧ ∃ i, ∀ σ, F (σ ∘ siteReflection o i) = -F σ)) →
        MixingBound ν.val.toMeasure F H
          (C * ((r : ℝ) / R) ^ j * Real.sqrt (density ν R / density ν r)) := by
  obtain ⟨a, A, ha, hA, he⟩ := exists_exterior_crossRatio ν
  obtain ⟨b, B, _, _, hm⟩ := exists_mirror_exterior ν false
  refine ⟨max a b, max A B, ha.trans (le_max_left _ _), hA.trans_le (le_max_left _ _), ?_⟩
  intro o r R hr hR S T hs ht F H lf lh j hj
  have ha' := (Nat.mul_le_mul_right r (le_max_left a b)).trans hR
  have hb' := (Nat.mul_le_mul_right r (le_max_right a b)).trans hR
  rcases hj with rfl | ⟨rfl, i, ho⟩
  · rw [Real.rpow_zero, mul_one]
    have h : MixingBound ν.val.toMeasure F H (A * Real.sqrt (density ν R / density ν r)) := by
      rw [spin_mixing_iff ν lf lh]
      apply integral_covariance_le_of_eventually ν lf lh
      apply Eventually.of_forall
      intro N
      have hc := he (box N) o r R hr ha' (inside (box N) o r) (outside (box N) o R)
        (fun _ hx => mem_inside.mp hx) (fun _ hx => mem_outside.mp hx) 0
      have hbound := covariance_of_crossRatio hc (le_add_of_nonneg_right (by positivity))
        (lf.restrict_inside hs N) (lh.restrict_outside ht N)
      rw [add_sub_cancel_left] at hbound
      exact hbound
    exact h.mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  · rw [Real.rpow_one]
    have h : MixingBound ν.val.toMeasure F H
        (B * ((r : ℝ) / R) * Real.sqrt (density ν R / density ν r)) := by
      rw [spin_mixing_iff ν lf lh, lf.integral_mirror_odd ν ho, zero_mul, sub_zero]
      exact hm o r R hr hb' i S T hs ht F H lf lh ho (by simp)
    exact h.mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (Real.sqrt_nonneg _))

/-- The first reading need not be spin-even when the second one is. -/
theorem exists_second_even_boxes (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 2 ≤ b ∧ 0 < C ∧
      ∀ (o p : Site) (r l R : ℕ), 0 < r → 0 < l →
      b * r ≤ R → b * l ≤ R → 2 * R ≤ latticeRadius (p - o) →
      ∀ S T : Finset Site, (∀ x ∈ S, latticeRadius (x - o) ≤ r) →
        (∀ x ∈ T, latticeRadius (x - p) ≤ l) →
      ∀ F H : SpinConfiguration → ℝ, SpinLocal S F → SpinLocal T H →
        (∀ σ, H (fun x => !σ x) = H σ) → ∀ j : ℝ,
        (j = 0 ∨ (j = 1 ∧ ∃ i, ∀ σ, F (σ ∘ siteReflection o i) = -F σ)) →
        MixingBound ν.val.toMeasure F H
          (C * ((r : ℝ) / R) ^ j * (density ν R / density ν r) * (density ν R / density ν l)) := by
  obtain ⟨b, C, hb, hc, h⟩ := exists_measure_boxes ν
  refine ⟨b, C, hb, hc, ?_⟩
  intro o p r l R hr hl hR hL hsep S T hs ht F H lf lh eh j hj
  have hd := density_pos ν ((Nat.mul_pos (show 0 < b by omega) hr).trans_le hR)
  have hdr := density_pos ν hr
  have hdl := density_pos ν hl
  apply of_evenPart_left (by positivity) lf lh eh
  apply h o p r l R hr hl hR hL hsep S T hs ht _ _ lf.evenPart lh (evenPart_even F) eh j
  rcases hj with hj | ⟨hj, i, hi⟩
  · exact Or.inl hj
  · exact Or.inr ⟨hj, i, evenPart_odd hi⟩

end UniqueCFT.Mixing

end
