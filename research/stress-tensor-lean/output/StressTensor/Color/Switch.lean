module

public import StressTensor.Color.Main
public import StressTensor.Color.Extension
import StressTensor.ParityBridge.Cluster
import StressTensor.ParityBridge.Localization

/-! A single copy of each color reverses the parity of all four slots.
The extra probes are shrunk toward the origin, with the original probes
and the state both on the exterior side of the radial gap. -/

@[expose] public section
noncomputable section
namespace StressTensor.Color

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial StressTensor.Cone StressTensor.ParityBridge

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ} {hcf : IsConformalField μ Δ}
    {x : Space μ} {n : ℕ} {c : Fin n → Fin 4} {f : Fin n → RealTest}

/-- Preserve detection while appending the four-color vacuum word. -/
theorem append_positive (hx : Lowest hμ hcf x)
    (hf : ∀ i, Probe (f i)) (hi : ∀ i, tsupport ⇑(f i) ⊆ inside 1)
    (hd : ∀ i j, i ≠ j → Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j)))
    (hn : (∫ ω, x.val ω * word c f ω ∂μ.toMeasure) ≠ 0) :
    ∃ g : Fin (n+4) → RealTest, (∀ i, Probe (g i)) ∧
      (∀ i, tsupport ⇑(g i) ⊆ inside 1) ∧
      (∀ i j, i ≠ j → Disjoint (tsupport ⇑(g i)) (tsupport ⇑(g j))) ∧
      (∫ ω, x.val ω * word (Fin.append c id) g ω ∂μ.toMeasure) ≠ 0 := by
  obtain ⟨g, hg, he, hw⟩ := exists_positive hμ
  have hv : MemLp (fun ω => x.val ω * word c f ω) 2 μ.toMeasure := by
    simpa only [mul_comm] using lowest_product hx (word_memLp hμ c f)
  have hl := cluster hμ hcf (word_memLp hμ id g) hv
    (word_inside μ id hg) (state_word_outside x c hf)
  obtain ⟨t, ht⟩ := (extend_of_limit hf hi hd hn hg he hw.ne' hl).exists
  exact ⟨Fin.append f (fun i => dilate Δ t (g i)), ht⟩

end StressTensor.Color
end
