module

public import StressTensor.IsingIII.EvenCurrent.Word
import StressTensor.Separation.Level

/-! A first descendant is linear both in the direction and on a fixed
energy level of the input. No derivative on the entire sphere is needed. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.IsingIII.RadialSpin.Odd

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {u : Space μ}

/-- Expand a directional descendant in the three Cartesian axes. -/
theorem descendant_axes (hu : Mode hcf.1 d u) (w : Point 2) :
    descendant hμ hcf.1 d w u =
      ∑ i : Fin 3, w i • descendant hμ hcf.1 d (axis i) u := by
  rw [Fin.sum_univ_three]
  conv_lhs => rw [Separation.vector_decomposition w]
  rw [Unitarity.descendant_add_direction hμ hcf hu,
    Unitarity.descendant_direction hμ hcf hu, Unitarity.descendant_smul_direction hμ hcf hu]

/-- Move the derivative through a finite linear combination at one energy. -/
theorem descendant_sum {ι : Type*} [Fintype ι] {V : ι → Space μ}
    (hV : ∀ i, Mode hcf.1 d (V i)) (c : ι → ℝ) (w : Point 2) :
    descendant hμ hcf.1 d w (∑ i, c i • V i) =
      ∑ i, c i • descendant hμ hcf.1 d w (V i) := by
  let F : ι → level hcf.1 d := fun i => ⟨V i, (mem_level_iff hμ hcf).mpr (hV i)⟩
  have he := map_sum (Separation.lineDerivative hμ hcf d w) (fun i => c i • F i) Finset.univ
  simp only [map_smul] at he
  change descendant hμ hcf.1 d w (∑ i, c i • F i).val =
    ∑ i, c i • descendant hμ hcf.1 d w (F i).val at he
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at he
  exact he

end StressTensor.IsingIII.EvenCurrent
end
