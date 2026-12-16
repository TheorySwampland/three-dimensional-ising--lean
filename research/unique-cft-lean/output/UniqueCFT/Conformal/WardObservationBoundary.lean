module

public import UniqueCFT.Conformal.WardObservationIndependence
public import UniqueCFT.Conformal.ObservationBoundDensityModel
public import UniqueCFT.Conformal.ObservationBoundSignal

/-! On the original coupling the initial strip reads only spins in the
strip, the first noise there, and an independent second noise elsewhere.
This follows directly from the exact masked likelihood representation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid.Report

open MeasureTheory ProbabilityTheory Filter QFTInfra.Foundation QFTModel.Ising3D Tiling

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}
    (e : G.Report) {n : ℕ} {S : Set (Point 2)}

/-- For fixed noise, a masked input depends on the spins read in the
visible region, including any sites on half-open mesh faces. -/
theorem maskedInput_congr (n : ℕ) (T : Finset ↥(grid G.N G.K))
    {σ τ : SpinConfiguration}
    (he : ∀ x ∈ (gridMask G.N G.M G.K).region T,
      σ ((G.sampler n).site x) = τ ((G.sampler n).site x))
    (w : e.Noise n) :
    e.maskedInput n T 0 (σ, w) = e.maskedInput n T 0 (τ, w) := by
  let A := (gridMask G.N G.M G.K).region T
  let h := e.stable n T
  let X := e.signal n 0 (pattern (G.sites n) σ)
  let Y := e.signal n 0 (pattern (G.sites n) τ)
  apply Subtype.ext
  apply Lp.ext
  change ⇑(switchInput A (X.val + w.1.val) w.2.val) =ᵐ[volume]
    ⇑(switchInput A (Y.val + w.1.val) w.2.val)
  filter_upwards [switchInput_apply h.measurable (X.val + w.1.val) w.2.val,
    switchInput_apply h.measurable (Y.val + w.1.val) w.2.val,
    Lp.coeFn_add X.val w.1.val, Lp.coeFn_add Y.val w.1.val,
    e.signal_ae n 0 σ, e.signal_ae n 0 τ] with x hx hy hX hY hσ hτ
  by_cases hxA : x ∈ A
  · rw [hx.1 hxA, hy.1 hxA, hX, hY, Pi.add_apply, Pi.add_apply]
    have ht : timeParameter (signedStep s.h 0) = 0 := by simp [timeParameter, signedStep]
    have hs : specialMap 0 x = x := by simp [specialMap, specialDenom, sqLength]
    simp only [X, Y, hσ, hτ, spinSignal, ht, hs, spinValue, he x hxA]
  · rw [hx.2 hxA, hy.2 hxA]

/-- Fixed mask, fixed spin: a measurable reading of the spliced input
retains only the visible part of the first noise. -/
theorem maskedInput_localNoise (n : ℕ) (T : Finset ↥(grid G.N G.K))
    {g : (e.family n).span → ℝ} (hg : Measurable g) :
    e.LocalNoise (e.stable n T) (g ∘ e.maskedInput n T 0) := by
  intro σ
  let h := e.stable n T
  let X := e.signal n 0 (pattern (G.sites n) σ)
  constructor
  · have hm : Measurable (fun w : e.Noise n => (X + w.1, w.2)) := by fun_prop
    exact hg.comp (h.measurePreserving_select.measurable.comp hm)
  · intro x y z
    change g (h.select (X + h.select x y) z) = g (h.select (X + x) z)
    rw [add_comm X, h.select_signal, h.select_select, add_comm X, h.select_signal]

variable {e} {D : e.Logs}

theorem ExactMaskModel.boundary_reads (h : e.ExactMaskModel D) (n : ℕ) :
    Reads (G.sampler n) (gridMask G.N G.M G.K).boundary
      (noiseMean (e.noiseMeasure n)
        (((D n).contrast (timeParameter s.h)).full (gridMask G.N G.M G.K).boundary)) := by
  rw [h.boundary_contrast_eq n]
  refine Reads.noiseMean (.of_forall fun w => ?_)
  intro σ τ he
  have he' := e.maskedInput_congr n ∅ (σ := σ) (τ := τ)
    (by simpa only [Mask.region_empty] using he) w
  simp only [he']

theorem ExactMaskModel.boundary_localNoise (h : e.ExactMaskModel D) (n : ℕ) :
    e.LocalNoise (e.stable n ∅)
      (((D n).contrast (timeParameter s.h)).full (gridMask G.N G.M G.K).boundary) := by
  rw [h.boundary_contrast_eq n]
  have hm (j : Fin 3) : Measurable (e.density n j) :=
    (Mixture.continuous_density _ _).measurable
  exact e.maskedInput_localNoise n ∅ ((hm 1).log.sub (hm 2).log)

theorem ExactMaskModel.boundary_indep (h : e.ExactMaskModel D)
    (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ 1/2) (hM : 4 * G.M ≤ G.N) (hL : 1 < s.L)
    (n : ℕ) (σ : SpinConfiguration) :
    IndepFun (fun w => ((D n).contrast (timeParameter s.h)).full
      (gridMask G.N G.M G.K).boundary (σ, w))
      (fun w => Real.cos (e.readout n (e.observation n 0 (σ, w)))) (e.noiseMeasure n) :=
  e.indep_reference (e.stable n ∅) (zero_on_boundary (G := G) hf hM hL)
    (h.boundary_localNoise n) σ

end UniqueCFT.Observation.Spin.AlignedGrid.Report
end
