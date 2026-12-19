module

public import StressTensor.IsingIII.TTT.Wick.Step
public import StressTensor.IsingIII.TTT.Wick.Derivative

/-! Exact scalar jets on the three axial edges of a Wick contraction. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

/-- The exact real derivative is the integer edge entry divided by
32, including the sign of each odd-order normal factor. -/
theorem jet_edge {s : ℤ} (hs : IsStep s) {w : Word} (hw : w.length ≤ 4) :
    jet w ((s : ℝ) • pole) = (edgeJet s w : ℝ) / 32 := by
  have hx := step_ne hs
  rw [edgeJet_div hs hw]
  rcases w with _ | ⟨i, _ | ⟨j, _ | ⟨k, _ | ⟨l, _ | ⟨m, w⟩⟩⟩⟩⟩
  · simp [jet, green, unitJet]
  · rw [jet_one hx, unitJet, step_normal hs]
    norm_num
  · rw [jet_two hx, unitJet]
    simp only [step_normal hs]
    norm_num
  · rw [jet_three hx, unitJet]
    simp only [step_normal hs]
    norm_num
  · rw [jet_four hx, unitJet]
    simp only [step_normal hs]
    norm_num
  · simp only [List.length_cons] at hw
    omega

end StressTensor.IsingIII.TTT.Wick
end
