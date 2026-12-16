module

public import UniqueCFT.Conformal.Probe.Average
import Mathlib.Tactic.Positivity

/-! Removing the collision and boundary layers from the probe argument.
Only the target cost is uniform. The cutoffs, approximation width, and
the auxiliary probability law may vary with the desired tolerance. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory Filter

variable {Y W : Type*} [MeasurableSpace Y] [MeasurableSpace W]
  {μ : Measure Y} {ν : Measure W} [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
  {A ε : ℝ}

/-- A finite integral test. The good set excludes collisions and points
close to the edge of the spatial window. The field values on its
complement are controlled directly, without estimating derivatives there. -/
def Tested (μ : Measure Y) (ν : Measure W) (f : Y → ℝ) (A ε : ℝ) : Prop :=
  ∃ G : Set Y, MeasurableSet G ∧ (∫ y in Gᶜ, f y ^ 2 ∂μ) ≤ ε ∧
    ∃ V : Y × W → ℝ, MemLp V 2 ((μ.restrict G).prod ν) ∧
      (∀ᵐ y ∂μ.restrict G, |f y - ∫ w, V (y, w) ∂ν| ≤ ε) ∧
      ∀ᵐ w ∂ν, (∫ y in G, V (y, w) ^ 2 ∂μ) ≤ A + ε

/-- Account for the three errors of the test in a single uniform bound. -/
theorem Tested.sq_le {f : Y → ℝ} (h : Tested μ ν f A ε) (he : 0 ≤ ε)
    (hf : MemLp f 2 μ) :
    (∫ y, f y ^ 2 ∂μ) ≤ A + ε * ((∫ y, f y ^ 2 ∂μ) + (μ.real Set.univ + 2)) := by
  obtain ⟨G, hG, hc, V, hV, hfit, hb⟩ := h
  have h₁ := average_sq_le (hf.restrict (s := G)) hV hfit hb
  have h₂ : (μ.restrict G).real Set.univ ≤ μ.real Set.univ := by
    rw [Measure.real, Measure.restrict_apply_univ]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
  have h₃ := setIntegral_le_integral hf.integrable_sq (s := G)
    (ae_of_all _ fun _ => sq_nonneg _)
  have h₄ := integral_add_compl hG hf.integrable_sq
  linarith [mul_le_mul_of_nonneg_left (add_le_add h₃ h₂) he]

/-- Each order may use different cutoffs and a different microscopic
threshold. No common probability space of all exterior records is needed. -/
theorem eventually_sq_le_of_tests {ι : Type*} {l : Filter ι}
    {Z : ι → Type*} [∀ i, MeasurableSpace (Z i)]
    {κ : ∀ i, Measure (Z i)} [∀ i, IsFiniteMeasure (κ i)]
    {f : ∀ i, Z i → ℝ} {M : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hm : ∀ᶠ i in l, (κ i).real Set.univ ≤ M)
    (hf : ∀ᶠ i in l, MemLp (f i) 2 (κ i))
    (htest : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, ∃ ν : Measure W,
      IsProbabilityMeasure ν ∧ Tested (κ i) ν (f i) A δ)
    (c : ℝ) (hc : A < c) : ∀ᶠ i in l, (∫ z, f i z ^ 2 ∂κ i) ≤ c := by
  obtain ⟨δ, hδ, hd⟩ := exists_tolerance (V := M + 2) hA (by positivity) hc
  filter_upwards [hm, hf, htest δ hδ] with i hi hfi hti
  obtain ⟨ν, hν, ht⟩ := hti
  exact (hd _ _ (add_le_add_left hi 2) (ht.sq_le hδ.le hfi)).le

end UniqueCFT.Probe
end
