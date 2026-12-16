module

public import UniqueCFT.Lattice.Loop.Time
public import UniqueCFT.Selection.Loop.Balance
public import UniqueCFT.Selection.Balance

/-!
# A nonpositive limiting difference from the critical state

This is a lattice-only selection theorem. It uses the disk identity,
the two-shell estimates and strong subadditivity. There is no assumption
on continuum window transfer or on existence of a stationary tangent.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Selection Selection.Loop Entropy.Sweep QFTModel.Ising3D Filter Set MeasureTheory
open scoped Topology

variable (ν : CriticalState) {α : ℝ}

theorem plane_smoothed_gap_prefix (hα : 0 < α) :
    ∃ U : ℝ, ∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable (fun t => smooth α (straightLog (planeEntropy ν)) t -
        smooth α (pairLog (planeEntropy ν)) t) volume 0 T ∧
      (∫ t in (0:ℝ)..T, smooth α (straightLog (planeEntropy ν)) t -
        smooth α (pairLog (planeEntropy ν)) t) ≤ U := by
  obtain ⟨_, _, h⟩ := planeLogEstimate ν
  obtain ⟨_, _, hp⟩ := planePairLog_bounds ν
  exact ⟨_, fun _ hT => cumulative_balance h (fun z => (hp z).1) hα hT⟩

theorem plane_smoothed_pair_bound (hα : 0 < α) :
    ∃ K : ℝ, ∀ t : ℝ, smooth α (pairLog (planeEntropy ν)) t ∈ Icc 0 K := by
  obtain ⟨K, _, h⟩ := planePairLog_bounds ν
  refine ⟨K, fun t => ⟨smooth_nonneg hα (fun v => (h v).1) _, ?_⟩⟩
  let F := fun v => timeKernel α v * pairLog (planeEntropy ν) (t+v)
  have hm : Measurable F :=
    (measurable_kernel α).mul ((pair_continuous (planeStripEntropy ν)).measurable.comp
      (measurable_const.add measurable_id))
  have hp (v : ℝ) : F v ≤ timeKernel α v * K :=
    mul_le_mul_of_nonneg_left (h _).2 (timeKernel_nonneg hα v)
  have hg := (kernel_integrable hα).mul_const K
  have hf : Integrable F := hg.mono' hm.aestronglyMeasurable (Eventually.of_forall fun v =>
    (Real.norm_of_nonneg (show 0 ≤ F v from
      mul_nonneg (timeKernel_nonneg hα v) (h _).1)).le.trans (hp v))
  exact (integral_mono hf hg hp).trans_eq (by rw [integral_mul_const, kernel_mass hα, one_mul])

/-- Both readings converge along one sequence of arbitrarily large
logarithmic radii, with straight cost at most strip cost in the limit. -/
theorem plane_balanced_sequence (hα : 0 < α) :
    ∃ (t : ℕ → ℝ) (y x : ℝ), Tendsto t atTop atTop ∧
      Tendsto (smooth α (straightLog (planeEntropy ν)) ∘ t) atTop (𝓝 y) ∧
      Tendsto (smooth α (pairLog (planeEntropy ν)) ∘ t) atTop (𝓝 x) ∧
      0 ≤ y ∧ y ≤ x := by
  obtain ⟨K, hx⟩ := plane_smoothed_pair_bound ν hα
  obtain ⟨U, h⟩ := plane_smoothed_gap_prefix ν hα
  obtain ⟨t, y, x, ht, hy, hx', hn, hl, _⟩ :=
    exists_balanced_readings
      (smooth_nonneg hα (planeStripEntropy ν).straight_nonneg) hx h
  exact ⟨t, y, x, ht, hy, hx', hn, hl⟩

end UniqueCFT
end
