module

public import StressTensor.Mirror.Reflection

/-! The two lattice mirror characters land in their corresponding
continuum subspaces on every common realization. The mesh b witnessing
the continuum law is fixed independently of all extractions. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Transfer UniqueCFT.Mixing
open UniqueCFT.Radial (axis reflectLp)
open UniqueCFT.Report.Spatial (Cube)

variable {ν : CriticalState} {p : NormalizationTest} {a b : ℕ → ℝ} {μ : FieldLaw}
    {u : ℕ → Ambient ν} {x : Lp ℝ 2 μ.toMeasure} {k : Frame} {t : ℕ → ℝ}

theorem implements_second : Implements Frame.tilted.second (axis 0 - axis 1) := by
  have he : Cube.exchange 0 1 = Cube.exchange 1 0 := by
    simp only [Cube.exchange, Equiv.swap_comm (0:Fin 3) 1]
  rw [Frame.second, he]
  exact implements_swap (by decide)

def LocalCharacter (hμ : IsSubsequentialScalingLimit ν p b μ) :
    Frame → Lp ℝ 2 μ.toMeasure → Prop
  | .axis => Shear.LocalSector hμ
  | .tilted => Shear.LocalDiagonal hμ

theorem weak_sector (hμ : IsSubsequentialScalingLimit ν p b μ)
    (r : Realization ν p a μ) (h : WeakReading r u x)
    (hs : ∀ j, u j ∈ unitRim ν k (t j)) : LocalCharacter hμ k x := by
  have hb (j : ℕ) : ‖u j‖ ≤ 1 := (hs j).2
  have hl (j : ℕ) : OnRim ν k (t j) (u j) := (hs j).1
  unfold OnRim at hl
  choose F hF hχ hu using hl
  have even := weak_even hμ r h hb hF hu (fun j => (hχ j).even)
  have first {y : Point 2} (he : Implements k.first y) : reflectLp hμ y x = -x := by
    simpa only [neg_one_smul] using weak_reflect hμ r h hb hF hu he (-1)
      (by simp only [neg_one_mul]; exact fun j => (hχ j).first)
  have second {y : Point 2} (he : Implements k.second y) : reflectLp hμ y x = -x := by
    simpa only [neg_one_smul] using weak_reflect hμ r h hb hF hu he (-1)
      (by simp only [neg_one_mul]; exact fun j => (hχ j).second)
  have third : reflectLp hμ (axis 2) x = x := by
    simpa only [one_smul] using weak_reflect hμ r h hb hF hu (implements_axis 2) 1
      (by simp only [one_mul]; exact fun j => (hχ j).third)
  have swap {y : Point 2} (he : Implements k.swap y) : reflectLp hμ y x = x := by
    simpa only [one_smul] using weak_reflect hμ r h hb hF hu he 1
      (by simp only [one_mul]; exact fun j => (hχ j).swap)
  cases k with
  | axis =>
    exact ⟨even, first (implements_axis 0), second (implements_axis 1), third,
      swap (implements_swap (by decide : (0:Fin 3) ≠ 1))⟩
  | tilted =>
    exact ⟨even, first implements_tilted, second implements_second, third,
      swap (implements_axis 1)⟩

end StressTensor.Mirror
end
