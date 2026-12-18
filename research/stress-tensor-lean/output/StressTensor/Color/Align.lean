module

public import StressTensor.Color.Switch
public import StressTensor.ParityBridge.Selection
import StressTensor.Detect.Main

/-! Each nonzero lowest state has a detector on the required side of
the sphere. If their characters disagree, change the inner detector
by the four-color extension, preserving the nonzero matrix element. -/

@[expose] public section
noncomputable section
namespace StressTensor.Color

open MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial StressTensor.Cone StressTensor.ParityBridge

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ} {hcf : IsConformalField μ Δ}
    {x y : Space μ}

/-- The exterior word detects x and the interior word detects y.
All four color counts agree modulo two. -/
theorem aligned (hx : Lowest hμ hcf x) (hy : Lowest hμ hcf y) (nx : x ≠ 0) (ny : y ≠ 0) :
    ∃ (n m : ℕ) (c : Fin n → Fin 4) (d : Fin m → Fin 4)
      (f : Fin n → RealTest) (g : Fin m → RealTest), parity c = parity d ∧
      (∀ i, Probe (f i)) ∧ (∀ i, tsupport ⇑(f i) ⊆ outside 1) ∧
      (∀ i j, i ≠ j → Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j))) ∧
      (∫ ω, x.val ω * word c f ω ∂μ.toMeasure) ≠ 0 ∧
      (∀ i, Probe (g i)) ∧ (∀ i, tsupport ⇑(g i) ⊆ inside 1) ∧
      (∀ i j, i ≠ j → Disjoint (tsupport ⇑(g i)) (tsupport ⇑(g j))) ∧
      (∫ ω, y.val ω * word d g ω ∂μ.toMeasure) ≠ 0 := by
  obtain ⟨n, c, f, hf, hfo, hfd, hxf⟩ := detect_outside hμ nx
  obtain ⟨m, d, g, hg, hgi, hgd, hyg⟩ := detect_inside hμ ny
  rcases align (parity_of_nonzero hy hyg) (parity_of_nonzero hx hxf) with hp | hp
  · exact ⟨n, m, c, d, f, g, (paired_append_iff.mp hp).symm,
      hf, hfo, hfd, hxf, hg, hgi, hgd, hyg⟩
  obtain ⟨u, hu⟩ := append_positive hy hg hgi hgd hyg
  exact ⟨n, m+4, c, Fin.append d id, f, u, (paired_append_iff.mp hp).symm,
    hf, hfo, hfd, hxf, hu⟩

end StressTensor.Color
end
