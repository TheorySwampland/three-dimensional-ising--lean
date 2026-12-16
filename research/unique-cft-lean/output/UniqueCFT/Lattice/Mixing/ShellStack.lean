module

public import UniqueCFT.Lattice.Mixing.Background
public import UniqueCFT.Lattice.PlaneShell
import Mathlib.Tactic.Linarith

/-! A single-layer bound suffices for the entire sloping and capped shell. -/

@[expose] public section
noncomputable section

namespace UniqueCFT.PlaneShell

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Record

variable {n : ℕ} {ω : Circle × ℂ} {x y l t a C : ℝ} {S T : Finset ↥(box n)}

/-- At each layer use the distance budget h comparable to `a + H i`. -/
theorem stack_level (level : Site → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (ha : 0 < a) (hC : 0 ≤ C)
    (hhalf : ∀ i ∈ S, 0 ≤ i.val 0)
    (hsize : ∀ i ∈ S, H i.val ≤ L + 13 * a ∧
      |level i.val| ≤ 13 * a + H i.val)
    (hsep : ∀ i ∈ S, ∀ j ∈ T, a + H i.val ≤ 32 * (latticeRadius (j.val - i.val) : ℝ))
    (hlayer : ∀ h : ℝ, a ≤ h → ∀ P : Finset ↥(box n),
      (∀ i ∈ P, 0 ≤ i.val 0) → (∀ i ∈ P, H i.val ≤ 2 * h) →
      (∀ i ∈ P, |level i.val| ≤ 15 * h) →
      (∀ i ∈ P, ∀ j ∈ T, h ≤ 32 * (latticeRadius (j.val - i.val) : ℝ)) →
      BackgroundBound P T (Real.exp (C * (1 + L / h)))) :
    BackgroundBound S T (Real.exp ((15 * C) * (1 + L / a))) := by
  have hd : Disjoint S T := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    have h := hsep i hi i hj
    simp [show latticeRadius 0 = 0 by decide] at h
    exact (add_pos_of_pos_of_nonneg ha (show 0 ≤ H i.val from abs_nonneg _)).not_ge h
  refine BackgroundBound.of_dyadic_layers hd hL ha hC
    (fun i => a + H i.val) ?_ ?_
  · intro i hi
    exact ⟨le_add_of_nonneg_right (abs_nonneg _), by linarith only [(hsize i hi).1]⟩
  · intro h h₀ P hp hP
    refine hlayer h h₀ P (fun i hi => hhalf i (hp hi)) ?_ ?_ ?_
    · intro i hi
      linarith only [(hP i hi).2, ha]
    · intro i hi
      linarith only [(hsize i (hp hi)).2, h₀, (hP i hi).2, ha]
    · exact fun i hi j hj => (hP i hi).1.trans (hsep i (hp hi) j hj)

/-- Rectangle specialization for a rotated observation frame. -/
theorem stack_background (hl : 0 ≤ l) (ha : 0 < a) (hC : 0 ≤ C)
    (hhalf : ∀ i ∈ S, 0 ≤ i.val 0)
    (hsize : ∀ i ∈ S, H i.val ≤ max l t + 13 * a ∧
      |r ω x y l t i.val| ≤ 13 * a + H i.val)
    (hsep : ∀ i ∈ S, ∀ j ∈ T, a + H i.val ≤ 32 * (latticeRadius (j.val - i.val) : ℝ))
    (hlayer : ∀ h : ℝ, a ≤ h → ∀ P : Finset ↥(box n),
      (∀ i ∈ P, 0 ≤ i.val 0) → (∀ i ∈ P, H i.val ≤ 2 * h) →
      (∀ i ∈ P, |r ω x y l t i.val| ≤ 15 * h) →
      (∀ i ∈ P, ∀ j ∈ T, h ≤ 32 * (latticeRadius (j.val - i.val) : ℝ)) →
      BackgroundBound P T (Real.exp (C * (1 + max l t / h)))) :
    BackgroundBound S T (Real.exp ((15 * C) * (1 + max l t / a))) :=
  stack_level (r ω x y l t) (max l t) (hl.trans (le_max_left _ _)) ha hC hhalf hsize hsep hlayer

end UniqueCFT.PlaneShell

end
