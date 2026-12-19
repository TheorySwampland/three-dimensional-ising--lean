module

public import StressTensor.IsingIII.Covariance.Template.Basic
public import StressTensor.IsingIII.Covariance.Template.Block.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A nonzero response to a flip for a constant polarization persists
on a physical ball for every sufficiently fine positive mesh. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Template.Activity

open Filter QFTInfra.Foundation QFTModel.Ising3D
open scoped Topology
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.Fluctuation (toggle)

variable {ν : CriticalState} {B : SpinConfiguration → Site → Tensor}
    {r : ℕ} {H : Point 2 → Tensor} {a : ℝ}

/-- The finite difference seen by the anchors within range of a flip.
The two variables are the mesh and the physical location of the flip. -/
def gap (B : SpinConfiguration → Site → Tensor) (r : ℕ) (H : Point 2 → Tensor)
    (σ : SpinConfiguration) (w : ℝ × Point 2) : ℝ :=
  ∑ x ∈ box r, (contract (B σ x) (H (latticePoint w.1 x + w.2)) -
    contract (B (toggle {0} σ) x) (H (latticePoint w.1 x + w.2)))

theorem continuous_gap (B : SpinConfiguration → Site → Tensor) (r : ℕ)
    (hH : IsTensorTest H) (σ : SpinConfiguration) : Continuous (gap B r H σ) := by
  have hc (x : Site) : Continuous (fun w : ℝ × Point 2 => latticePoint w.1 x + w.2) :=
    (continuous_pi fun i => continuous_fst.mul (continuous_const (y := (x i : ℝ)))).add
      continuous_snd
  have ht (x : Site) (A : Tensor) : Continuous (fun w : ℝ × Point 2 =>
      contract A (H (latticePoint w.1 x + w.2))) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((hH.2.2 i j).continuous.comp (hc x))
  exact continuous_finsetSum _ fun x _ => (ht x _).sub (ht x _)

/-- The gap is uniform in both the mesh and the center.
Two candidate fillings suffice to find an increment of size at least d. -/
theorem stable_gap (hH : IsTensorTest H) (u : Point 2) (σ : SpinConfiguration)
    (hv : (∑ x ∈ box r, (contract (B σ x) (H u) -
      contract (B (toggle {0} σ) x) (H u))) ≠ 0) :
    ∃ d ρ : ℝ, 0 < d ∧ d ≤ 1 ∧ 0 < ρ ∧ ∀ a : ℝ, 0 < a → a < ρ →
      ∀ v : Point 2, ‖v - u‖ < ρ → 2 * d ≤ |gap B r H σ (a, v)| := by
  have he (x : Site) : latticePoint 0 x = 0 := by
    funext i
    exact zero_mul _
  have hp : 0 < |gap B r H σ (0, u)| := abs_pos.mpr (by simpa only [gap, he, zero_add]
    using hv)
  let d := min 1 (|gap B r H σ (0, u)| / 4)
  have hd : 2 * d < |gap B r H σ (0, u)| := by
    linarith only [hp, show d ≤ |gap B r H σ (0, u)| / 4 from min_le_right _ _]
  obtain ⟨ρ, hρ, hg⟩ := Metric.eventually_nhds_iff.mp
    (((continuous_gap B r hH σ).abs.tendsto (0, u)).eventually_const_lt hd)
  refine ⟨d, ρ, by unfold d; positivity, min_le_left _ _, hρ, ?_⟩
  intro a ha har v hv'
  apply le_of_lt
  apply hg
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨by simpa only [Real.dist_eq, sub_zero, abs_of_pos ha] using har,
    by simpa only [dist_eq_norm] using hv'⟩

end StressTensor.IsingIII.Covariance.Template.Activity
end
