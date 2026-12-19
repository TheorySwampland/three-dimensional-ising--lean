module

public import StressTensor.IsingIII.RadialSpin.Pseudo.Basic
import StressTensor.IsingIII.RadialSpin.Pseudo.Color.Selection
import StressTensor.Detect.Main
import StressTensor.ParityBridge.Localization

/-! Folded detectors on both sides of the sphere. The exterior words
separate all sphere records, while the interior word of a state with the
two odd mirrors supplies a positive state with those same signs. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Pseudo

open MeasureTheory UniqueCFT.Radial UniqueCFT.Transfer QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a b : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (r : Realization ν p b μ)
    {x : Space μ}

private theorem test_word (Δ : ℝ) {U : Set (Point 2)} {n : ℕ}
    {c : Fin n → Fin 4} {f : Fin n → RealTest}
    (hf : ∀ i, Cone.Probe (f i)) (hu : ∀ g u, Separation.act g u ∈ U → u ∈ U)
    (hs : ∀ i, tsupport ⇑(f i) ⊆ U)
    (hw : (∫ ω, x.val ω * Cone.word c f ω ∂μ.toMeasure) ≠ 0) :
    ∃ z ∈ localSpace μ U, ⟪x.val, z⟫ ≠ 0 ∧ Cone.Positive r Δ z ∧ Cone.Weighted r Δ z ∧
      (Wide hμ x → Cone.Character hμ z) := by
  have hm := Cone.word_memLp hμ c f
  let z : Ambient μ := hm.toLp _
  have hz : z =ᵐ[μ.toMeasure] Cone.word c f := hm.coeFn_toLp
  have hl : z ∈ localSpace μ U := mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((ParityBridge.word_local c hf hu hs).aestronglyMeasurable.congr hz.symm)
  refine ⟨z, hl, ?_, fun _ _ hv => hv.positive hf hz, Cone.Weighted.test r Δ hf hz,
    fun hx => Cone.character_of_word hμ hz (parity_of_wide hx hw)⟩
  rw [← UniqueCFT.Signed.integral_product]
  exact fun he => hw ((integral_congr_ae (hz.symm.mono fun ω h => congrArg (x.val ω * ·) h)).trans he)

theorem exterior_word (Δ : ℝ) (hn : x ≠ 0) :
    ∃ z ∈ localSpace μ (outside 1), ⟪x.val, z⟫ ≠ 0 ∧ Cone.Weighted r Δ z ∧
      (Wide hμ x → Cone.Character hμ z) := by
  obtain ⟨_, _, _, hf, hs, _, hw⟩ := Cone.detect_outside hμ hn
  obtain ⟨z, hl, he, _, ht, hc⟩ := test_word hμ r Δ hf
    (fun _ _ h => by simpa only [outside, Set.mem_ofPred_eq, Cone.act_radius] using h) hs hw
  exact ⟨z, hl, he, ht, hc⟩

variable {Δ : ℝ} (hcf : IsConformalField μ Δ)

include hcf in
theorem interior_point (hx : Wide hμ x) (hn : x ≠ 0) :
    ∃ y : Space μ, Wide hμ y ∧ Cone.Positive r Δ y.val ∧ ⟪x, y⟫ ≠ 0 := by
  obtain ⟨_, _, _, hf, hs, _, hw⟩ := Cone.detect_inside hμ hn
  obtain ⟨z, hl, he, hp, _, hc⟩ := test_word hμ r Δ hf
    (fun _ _ h => by simpa only [inside, Set.mem_ofPred_eq, Cone.act_radius] using h) hs hw
  refine ⟨shell hcf.1 1 z, of_character (hc hx) hcf.1, ?_, ?_⟩
  · rw [Cone.unit_shell]
    exact hp.project hμ hcf hl
  rw [Cone.unit_shell, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact he

include hμ in
/-- Positivity in opposite directions forces every exterior test to vanish. -/
theorem positive_pointed (hp : Cone.Positive r Δ x.val) (hn : Cone.Positive r Δ (-x.val)) :
    x = 0 := by
  by_contra hx
  obtain ⟨z, hz, he, ht, _⟩ := exterior_word hμ r Δ hx
  have h := hn z hz ht
  rw [inner_neg_left, neg_nonneg] at h
  exact he (le_antisymm h (hp z hz ht))

end StressTensor.IsingIII.RadialSpin.Pseudo
end
