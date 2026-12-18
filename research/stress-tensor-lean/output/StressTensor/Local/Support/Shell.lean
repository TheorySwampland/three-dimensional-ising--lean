module

public import StressTensor.Local.Fourier.Lift
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A smooth cutoff of a Schwartz test strictly inside the open cube.
The discarded squared mass in a shrinking boundary collar tends to zero. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Support

open Filter MeasureTheory Metric QFTInfra.Foundation QFTModel.Ising3D
open scoped Topology

def shell (R δ : ℝ) := {x : Point 2 | |‖x‖ - R| ≤ δ}

theorem shell_measurable (R δ : ℝ) : MeasurableSet (shell R δ) :=
  isClosed_le (continuous_norm.sub continuous_const).abs continuous_const |>.measurableSet

theorem shell_integrable (ψ : RealTest) (R δ : ℝ) :
    Integrable ((shell R δ).indicator fun x => (ψ x)^2) volume :=
  (ψ.memLp 2 volume).integrable_sq.indicator (shell_measurable R δ)

theorem shell_limit (ψ : RealTest) (R : ℝ) :
    Tendsto (fun δ : ℝ => ∫ x, (shell R δ).indicator (fun y => (ψ y)^2) x)
      (𝓝 0) (𝓝 0) := by
  have hz : ∀ᵐ x ∂(volume : Measure (Point 2)), x ∉ sphere 0 R := by
    simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using volume.addHaar_sphere (0 : Point 2) R
  have hb (δ : ℝ) : ∀ᵐ x ∂volume,
      ‖(shell R δ).indicator (fun y => (ψ y)^2) x‖ ≤ (ψ x)^2 := by
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ shell R δ
    · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg _)]
    rw [Set.indicator_of_notMem hx, norm_zero]
    exact sq_nonneg _
  have ht : ∀ᵐ x ∂volume,
      Tendsto (fun δ => (shell R δ).indicator (fun y => (ψ y)^2) x) (𝓝 0) (𝓝 0) := by
    filter_upwards [hz] with x hx
    rw [mem_sphere, dist_zero_right] at hx
    have hp : 0 < |‖x‖ - R| := abs_pos.mpr (sub_ne_zero.mpr hx)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [gt_mem_nhds hp] with δ hδ
    exact (Set.indicator_of_notMem (s := shell R δ) (a := x) (not_le_of_gt hδ) _).symm
  simpa only [integral_zero] using
    tendsto_integral_filter_of_dominated_convergence (fun x => (ψ x)^2)
      (.of_forall fun δ => (shell_integrable ψ R δ).aestronglyMeasurable)
      (.of_forall hb) (ψ.memLp 2 volume).integrable_sq ht

theorem trim (ψ : RealTest) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : RealTest, tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < R} ∧
      (∀ x, ‖x‖ ≤ R-δ → φ x = ψ x) ∧ (∀ x, |ψ x-φ x| ≤ |ψ x|) := by
  have hs : closedBall (0 : Point 2) (R-δ) ⊆ ball 0 R :=
    closedBall_subset_ball (sub_lt_self _ hδ)
  obtain ⟨V,hV,h₁,h₂,hc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_closedBall _ _) isOpen_ball hs
  obtain ⟨χ,hd,hb,hχ,he⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) hV isClosed_closedBall h₁
  have ht : tsupport (χ * (ψ : Point 2 → ℝ)) ⊆ closure V :=
    tsupport_mul_subset_left.trans (congrArg closure hχ).subset
  have hk : HasCompactSupport (χ * (ψ : Point 2 → ℝ)) :=
    hc.of_isClosed_subset (isClosed_tsupport _) ht
  refine ⟨hk.toSchwartzMap (hd.mul ψ.smooth'), ?_, ?_, ?_⟩
  · intro x hx
    simpa only [Set.mem_ofPred_eq, mem_ball, dist_zero_right] using h₂ (ht hx)
  · intro x hx
    change χ x * ψ x = ψ x
    rw [(he x).mp (mem_closedBall.mpr (by rwa [dist_zero_right])), one_mul]
  intro x
  have hh := hb (Set.mem_range_self x)
  change |ψ x - χ x * ψ x| ≤ |ψ x|
  rw [← one_sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hh.2)]
  exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hh.1)

end StressTensor.Local.Support
end
