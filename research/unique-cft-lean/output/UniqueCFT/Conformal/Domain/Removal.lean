module

public import UniqueCFT.Conformal.Domain.Physical

/-! Passage to unbounded local observables. First take the limit of
bounded approximants with the time smoothing held fixed. Then remove
the smoothing using the regularity of the original vector. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Filter Set MeasureTheory
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {U : OneParameterUnitaryGroup E} {M : ModularAction E}
variable {P : Resolution M} {S : Heat U} {h c B : ℝ} {f : ℝ → ℝ} {x : E}
variable {ι : Type*} {l : Filter ι} [l.NeBot] {v : ι → E}

/-- Fixed smoothing width makes convergence of both graph components
follow from ordinary convergence and the common heat-tail estimate. -/
theorem graphApprox_smoothed (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hh : 0 < h) (hh' : h ≤ 1) (hc₀ : 0 < c)
    (hv : Tendsto v l (𝓝 x))
    (ht : ∀ᶠ j in l, ‖v j‖ ≤ B ∧ PhysicalTail P S f h (v j) B c)
    (hg : ∀ᶠ j in l, M.GraphApprox (energy U) U.generatorDomain (window U f h (v j))) :
    M.GraphApprox (energy U) U.generatorDomain (window U f h x) := by
  have hf₁ := hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hw := ((continuous_window U hf.continuous hc h).tendsto x).comp hv
  have he := ((continuous_window_energy U hf₁ hc hh.ne').tendsto x).comp hv
  have hj := Resolution.tendsto_generator hw
    (ht.mono fun _ hp => (hp.2.relative hh hh').window_tail hf hc hh hp.1 (by positivity))
  exact graphApprox_of_tendsto (window_mem U hf₁ hc hh.ne' x) hg hw hj he

/-- Removing the test kernel does not require the modular generator to
commute with the time group. -/
theorem graphApprox_remove (hx : SmoothVector U x) (hf : Continuous f) (hc : HasCompactSupport f)
    (hi : ∫ s : ℝ, f s = 1) (hB : 0 ≤ B) (hc₀ : 0 < c)
    (ht : ∀ᶠ h : ℝ in 𝓝[>] 0, PhysicalTail P S f h x B c)
    (hg : ∀ᶠ h : ℝ in 𝓝[>] 0, M.GraphApprox (energy U) U.generatorDomain (window U f h x)) :
    M.DifferentiableVector x ∧ M.GraphApprox (energy U) U.generatorDomain x := by
  have hw := window_tendsto U hf hc hi x
  have he := energy_window_tendsto U hf hc hi hx.mem
  have ht' := ht.mono fun _ h => h.uniform hx hf hc hB hc₀
  have hj := Resolution.tendsto_generator hw ht'
  exact ⟨(Resolution.tail_of_tendsto hw ht').graph.1,
    graphApprox_of_tendsto hx.mem hg hw hj he⟩

/-- An ordinary convergent sequence of local vectors suffices. Uniform
bounds are needed only on their vacuum norms and the widths of the
two real localization boxes, not on their operator norms. -/
theorem graphApprox_of_local_limits (hx : SmoothVector U x)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hi : ∫ s : ℝ, f s = 1)
    (hB : 0 ≤ B) (hc₀ : 0 < c) (hv : Tendsto v l (𝓝 x))
    (hlocal : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ j in l, ‖v j‖ ≤ B ∧
      PhysicalTail P S f h (v j) B c ∧
      M.GraphApprox (energy U) U.generatorDomain (window U f h (v j))) :
    M.DifferentiableVector x ∧ M.GraphApprox (energy U) U.generatorDomain x := by
  refine graphApprox_remove hx hf.continuous hc hi hB hc₀ (P := P) (S := S) ?_ ?_
  · exact hlocal.mono fun _ hj => PhysicalTail.of_tendsto hv (hj.mono fun _ hp => hp.2.1)
  · filter_upwards [hlocal, self_mem_nhdsWithin,
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num) : ∀ᶠ t in 𝓝 (0 : ℝ), t < 1).filter_mono
        nhdsWithin_le_nhds] with h hj hh hh'
    exact graphApprox_smoothed hf hc hh hh'.le hc₀ hv
      (hj.mono fun _ hp => ⟨hp.1, hp.2.1⟩) (hj.mono fun _ hp => hp.2.2)

end UniqueCFT.Diamond.Domain
end
