module

public import UniqueCFT.Selection.PotentialCoarseWork

/-! The coarse comparison only uses the physical experiment on the
upper angular band. Extend its work by zero below the band and compare
it to the reference work of the moving table. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set
open scoped Topology Interval

/-- Zero extension below the physical band of a table at aperture ε. -/
def bandWork (ε : ℝ) (Y : ℝ → ℝ → ℝ) (t β : ℝ) : ℝ :=
  if ε / 4 ≤ β then Y t β else 0

/-- The corresponding zero extension in normalized angular coordinates. -/
def bandWing (W : MotionPoint → ℝ) (z : MotionPoint) : ℝ :=
  if 1 / 4 ≤ z.1 then W z else 0

variable {P : AngularProfile} {T : ℕ → ℕ} {A B C D q L : ℝ}
  {Z : ℕ → MotionPoint → ℝ} {S : ℕ → ℝ → ℝ} {e w : ℕ → ℝ}
  {Y : ℝ → ℝ → ℝ} {W : MotionPoint → ℝ} {χ : ℝ × ℝ → ℝ}

/-- The identity is needed only where the fixed physical angle belongs
to the band, up to a null set. -/
theorem bandWing.tested {α a b ε t : ℝ} (hε : 0 < ε)
    (heq : ∀ᵐ u ∂volume.restrict (Icc (1 / 4 : ℝ) 1),
      Y t (ε * u) = testedWing α a b χ W u t) :
    ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) 1),
      bandWork ε Y t (ε * u) = testedWing α a b χ (bandWing W) u t := by
  rw [ae_restrict_iff' measurableSet_Icc] at heq
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [heq] with u hu
  intro hmem
  have he : ε / 4 ≤ ε * u ↔ (1 : ℝ) / 4 ≤ u := by
    rw [show ε / 4 = ε * (1 / 4) by ring, mul_le_mul_iff_right₀ hε]
  by_cases hx : (1 : ℝ) / 4 ≤ u
  · rw [bandWork, ite_eq_left (he.mpr hx), hu ⟨hx, hmem.2⟩]
    simp only [testedWing, bandWing, ite_eq_left hx]
  · rw [bandWork, ite_eq_right (mt he.mp hx)]
    simp only [testedWing, Loop.smooth, bandWing, ite_eq_right hx, integral_zero, mul_zero]

/-- Generate the full coarse comparison from the same energy bound used
for the endpoint slices and the physical comparison on the band only. -/
theorem SliceEnergy.coarse_of_work
    (h : SliceEnergy P T (fun i t => workAverage P.α P.a P.b P.p t (Z i)) S e w A B)
    (hρ : P.ρ = powerDensity P.p) (hp : P.p < 1)
    (hc : LabelTest χ P.a P.b C) (hn : ∀ᵐ z ∂labelSquare P.a P.b, 0 ≤ χ z)
    (hz : ∀ᶠ i in atTop, (∀ᵐ z ∂motionLaw P.a P.b, 0 ≤ Z i z) ∧
      ∀ᶠ t in atTop, Integrable (workWeight P.α P.p t (Z i)) (motionLaw P.a P.b)) :
    ∀ᶠ i in atTop, ∀ (W : MotionPoint → ℝ) (Y : ℝ → ℝ → ℝ), Measurable W →
      (∀ z, 0 ≤ W z) →
      (∀ᵐ z ∂motionLaw P.a P.b, 1 / 4 ≤ z.1 → W z ≤ Z i z) →
      (∀ᶠ t in atTop, ∀ᵐ u ∂volume.restrict (Icc (1 / 4 : ℝ) 1),
        Y t (P.scale i * u) = testedWing P.α P.a P.b χ W u t) →
      CoarseBudget P i (1 - P.p)⁻¹ (workDensity P.p) (bandWork (P.scale i) Y) := by
  have hd : ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1),
      0 ≤ workDensity P.p u ∧ P.ρ u ≤ (1 - P.p)⁻¹ * workDensity P.p u := by
    rw [hρ]
    exact workDensity.ae_dominates P.density.pos hp
  filter_upwards [h.coarse (inv_pos.mpr (sub_pos.mpr hp)).le hd, hz] with i hi hzi
  intro W Y hw hw₀ hdom heq
  have hm : Measurable (bandWing W) :=
    Measurable.ite (measurableSet_le measurable_const measurable_fst) hw measurable_const
  have hn' : ∀ z, 0 ≤ bandWing W z := by
    intro z
    unfold bandWing
    split
    · exact hw₀ _
    · exact le_rfl
  have hl : ∀ᵐ z ∂motionLaw P.a P.b, bandWing W z ≤ Z i z := by
    filter_upwards [hdom, hzi.1] with z hz' hz₀
    unfold bandWing
    split
    · exact hz' ‹_›
    · exact hz₀
  apply hi _ C hc.nonneg
  filter_upwards [heq, hzi.2] with t ht ht'
  exact hc.compare_work hn P.density.pos hp P.kernel hm hn' hl ht'
    (bandWing.tested (P.admissible i).1 ht)

/-- Use an upper estimate in the original fixed-angle form, while the
energy budget pays only for its restriction to the physical band. -/
theorem MovingControl.cofinal_of_band {i : ℕ} {V F : ℝ → ℝ} {Y₀ Y₁ c₀ c₁ : ℝ}
    (h : MovingControl P T A q) (hy : Loop.LinearIntegral F Y₀ Y₁)
    (hc : LabelTest χ P.a P.b B) (hn : ∀ᵐ z ∂labelSquare P.a P.b, 0 ≤ χ z)
    (hz : CoarseBudget P i D V (bandWork (P.scale i) Y)) (hL : 0 ≤ L) (hc₁ : 0 ≤ c₁)
    (hu : ∀ᶠ t : ℝ in atTop, ∀ᵐ β ∂volume.restrict (Icc (P.scale i / 4) (P.scale i)),
      fixedAngle P.α P.a P.b χ P.U t β ≤ c₀ + c₁ * Loop.smooth P.α F t + L * Y t β) :
    ∀ᶠ k in atTop, CofinalBound (sample (P.table k)) := by
  refine h.cofinal_of_loop (c₀ := c₀) hy hc hn hz hL hc₁ ?_
  filter_upwards [hu] with t ht
  filter_upwards [ht, ae_restrict_mem measurableSet_Icc] with β hβ hb
  rw [bandWork, ite_eq_left hb.1]
  exact hβ

end UniqueCFT.Selection
end
