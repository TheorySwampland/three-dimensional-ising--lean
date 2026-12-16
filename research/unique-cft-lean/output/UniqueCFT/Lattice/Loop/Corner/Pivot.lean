module

public import UniqueCFT.Lattice.Half.Disk
public import UniqueCFT.Entropy.Loop.Corner.PivotGain
public import UniqueCFT.Lattice.PlaneConvergence

/-! The pivot information bound for the critical nearest-neighbour
plane. Only the four finite entropy terms are taken to the limit.
The bound is uniform in the cap, the opening and the lattice frame. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner.Pivot

open QFTModel.Ising3D Filter Real
open scoped Topology

theorem exists_bound (ν : CriticalState) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} {b t : ℝ → ℝ}, 0 < T → Fits T b t →
      ∀ ω, sample (planeEntropy ν) T b t ω ≤ C * (1 + log (2 + T)) := by
  obtain ⟨C,d,hC,hd,h⟩ := exists_planeDiskDomination ν
  obtain ⟨F,hF⟩ := Half.exists_mesh
  have he := (mul_pos two_pos hC).le
  refine ⟨2 * Half.tipCost F (max 1 d) (2 * C),
    mul_nonneg two_pos.le (Half.tipCost_nonneg _ _ he),?_⟩
  intro T b t hT hf ω
  let A := sites ω (added T b t)
  let V := sites ω (roof T t)
  let E := sites ω (buffer T b t)
  have ht : Tendsto (fun n =>
      sample (finiteEntropy (planeBoxLaw n) (planeBox n)) T b t ω)
      atTop (𝓝 (sample (planeEntropy ν) T b t ω)) :=
    ((tendsto_planeBoxEntropy ν V).sub (tendsto_planeBoxEntropy ν (V \ A))).add
      ((tendsto_planeBoxEntropy ν (E \ (V \ A))).sub (tendsto_planeBoxEntropy ν (E \ V)))
  apply le_of_tendsto ht
  filter_upwards [tendsto_planeBox.eventually (eventually_ge_atTop E)] with n hn
  exact finite_bound (planeBoxLaw n) hF he (le_max_left _ _) hT hf (h.budget hd n ω) hn

end UniqueCFT.Entropy.Sweep.Shoulder.Corner.Pivot
end
