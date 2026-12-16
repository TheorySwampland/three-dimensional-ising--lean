module

public import UniqueCFT.Entropy.Loop.TorquePanel
public import UniqueCFT.Lattice.Half.Disk
public import UniqueCFT.Lattice.PlaneConvergence
import Mathlib.Tactic.Positivity

/-! Every bounded two-tip panel has a logarithmic information budget
on the original critical lattice, uniformly in position and in the
orientation of its conditioning region. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Half QFTModel.Ising3D Filter Real
open scoped Topology

theorem planePanelBudget (ν : CriticalState) {K : ℝ} (hk : 1 ≤ K) :
    ∃ D, 0 ≤ D ∧ Panel.Budget (planeEntropy ν) K D := by
  obtain ⟨C,d,hC,hd,h⟩ := exists_planeDiskDomination ν
  obtain ⟨F,hF⟩ := Panel.exists_meshAt K
  have he := (mul_pos two_pos hC).le
  refine ⟨2 * tipCost F (K*max 1 d) (2 * C),
    mul_nonneg two_pos.le (tipCost_nonneg _ _ he),?_⟩
  intro L hL A V E g
  apply g.mean
  intro ω
  let P := sites ω A
  let Q := sites ω V
  let U := sites ω E
  have ht : Tendsto (fun n => gain (finiteEntropy (planeBoxLaw n) (planeBox n)) P Q U)
      atTop (𝓝 (gain (planeEntropy ν) P Q U)) :=
    ((tendsto_planeBoxEntropy ν Q).sub (tendsto_planeBoxEntropy ν (Q \ P))).add
      ((tendsto_planeBoxEntropy ν (U \ (Q \ P))).sub (tendsto_planeBoxEntropy ν (U \ Q)))
  apply le_of_tendsto ht
  filter_upwards [tendsto_planeBox.eventually (eventually_ge_atTop U)] with n hn
  exact g.finite_gain (planeBoxLaw n) hF hk he (le_max_left _ _) hL (h.budget hd n ω) hn

end UniqueCFT
end
