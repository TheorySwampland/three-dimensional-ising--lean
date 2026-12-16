module

public import UniqueCFT.Lattice.Half.Disk
public import UniqueCFT.Entropy.Half.Upper
public import UniqueCFT.Lattice.PlaneConvergence
import Mathlib.Tactic.Positivity

/-! The logarithmic bound on the square sweep in the critical Ising
plane. It holds for every placement before the lattice average. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Half QFTModel.Ising3D Filter Real
open scoped Topology

theorem planeHalfGain (ν : CriticalState) :
    ∃ K, 0 ≤ K ∧ ∀ L : ℝ, 0 < L → ∀ ω : Circle × ℂ,
      sampleGain (planeEntropy ν) L ω ≤ K * (1 + log (2 + L)) := by
  obtain ⟨C,d,hC,hd,h⟩ := exists_planeDiskDomination ν
  obtain ⟨F,hF⟩ := exists_mesh
  have he := (mul_pos two_pos hC).le
  refine ⟨2 * tipCost F (max 1 d) (2 * C), mul_nonneg two_pos.le (tipCost_nonneg _ _ he),?_⟩
  intro L hL ω
  let A := sites ω (sector L)
  let V := sites ω (square L)
  let E := sites ω (chamber L)
  have ht : Tendsto (fun n => sampleGain (finiteEntropy (planeBoxLaw n) (planeBox n)) L ω)
      atTop (𝓝 (sampleGain (planeEntropy ν) L ω)) :=
    ((tendsto_planeBoxEntropy ν V).sub (tendsto_planeBoxEntropy ν (V \ A))).add
      ((tendsto_planeBoxEntropy ν (E \ (V \ A))).sub (tendsto_planeBoxEntropy ν (E \ V)))
  apply le_of_tendsto ht
  filter_upwards [tendsto_planeBox.eventually (eventually_ge_atTop E)] with n hn
  exact sampleGain_upper (planeBoxLaw n) hF he (le_max_left _ _) hL (h.budget hd n ω) hn

end UniqueCFT
end
