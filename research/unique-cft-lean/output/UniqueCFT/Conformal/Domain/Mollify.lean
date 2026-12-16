module

public import UniqueCFT.Conformal.Domain.OperatorIntegral

/-! Compact time smoothing gives an approximate identity in both the
Hilbert space and the graph norm of the Hamiltonian. At a fixed width
it also takes ordinary convergence to convergence in that graph norm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Filter MeasureTheory
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (U : OneParameterUnitaryGroup E) {f : ℝ → ℝ} {h : ℝ}

/-- The averaging operator can be formed without continuity in operator norm. -/
def smearing (hf : Continuous f) (hc : HasCompactSupport f) (h : ℝ) : E →L[ℂ] E :=
  OperatorFamily.average {
    op := fun s => U.U (h * s)
    continuous := fun x => (U.continuous x).comp (continuous_const.mul continuous_id)
    bound := 1
    estimate := fun s x => (norm_orbit U (h * s) x).le.trans_eq (one_mul _).symm } hf hc

theorem smearing_apply (hf : Continuous f) (hc : HasCompactSupport f) (h : ℝ) (x : E) :
    smearing U hf hc h x = window U f h x := rfl

theorem continuous_window (hf : Continuous f) (hc : HasCompactSupport f) (h : ℝ) :
    Continuous (window U f h) := (smearing U hf hc h).continuous

theorem smearing_time (hf : Continuous f) (hc : HasCompactSupport f) (h : ℝ) :
    PreservesTime U (smearing U hf hc h) := by
  intro t x
  have ht : PreservesTime U (U.U t) := by
    intro s y
    rw [← ContinuousLinearMap.comp_apply, ← U.add, add_comm, U.add,
      ContinuousLinearMap.comp_apply]
  exact (ht.map_window hf hc h x).symm

theorem energy_smearing (hf : Continuous f) (hc : HasCompactSupport f) (h : ℝ)
    {x : E} (hx : x ∈ U.generatorDomain) :
    energy U (window U f h x) = window U f h (energy U x) :=
  ((smearing_time U hf hc h).preserves_energy hx).2

theorem continuous_window_energy (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (hh : h ≠ 0) :
    Continuous (fun x : E => energy U (window U f h x)) := by
  simp_rw [energy_window U hf hc hh]
  exact continuous_const.smul (continuous_const.smul
    (continuous_window U hf.continuous_deriv_one hc.deriv h))

/-- The approximate identity converges on the entire Hilbert space. -/
theorem window_tendsto (hf : Continuous f) (hc : HasCompactSupport f)
    (hi : ∫ s : ℝ, f s = 1) (x : E) :
    Tendsto (fun h : ℝ => window U f h x) (𝓝[>] 0) (𝓝 x) := by
  have ht : Tendsto (fun h : ℝ => window U f h x) (𝓝[>] 0) (𝓝 (∫ s : ℝ, f s • x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun (h s : ℝ) => f s • U.U (h * s) x)
      (fun s => |f s| * ‖x‖)
      (Eventually.of_forall fun h => (integrable_window U hf hc h x).aestronglyMeasurable)
      (Eventually.of_forall fun h => Eventually.of_forall fun s => ?_)
      ((hf.integrable_of_hasCompactSupport hc).abs.mul_const _) ?_
    · simp only [norm_smul, Real.norm_eq_abs, norm_orbit, le_refl]
    · refine Eventually.of_forall fun s => ?_
      have h₀ : Continuous (fun t : ℝ => f s • U.U (t * s) x) :=
        continuous_const.smul ((U.continuous x).comp (continuous_id.mul continuous_const))
      simpa only [zero_mul, U.zero, one_apply_eq_self] using
        (h₀.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa only [integral_smul_const, hi, one_smul] using ht

theorem energy_window_tendsto (hf : Continuous f) (hc : HasCompactSupport f)
    (hi : ∫ s : ℝ, f s = 1) {x : E} (hx : x ∈ U.generatorDomain) :
    Tendsto (fun h : ℝ => energy U (window U f h x)) (𝓝[>] 0) (𝓝 (energy U x)) := by
  simp_rw [energy_smearing U hf hc _ hx]
  exact window_tendsto U hf hc hi _

end UniqueCFT.Diamond.Domain
end
