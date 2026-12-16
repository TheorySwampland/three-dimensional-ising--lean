module

public import UniqueCFT.Conformal.WardObservationLocality
public import UniqueCFT.Observation.MaskReadoutLocal
public import UniqueCFT.Observation.MaskReadoutMirror

/-! Locality of a corrected increment obtained by projecting the first
and the auxiliary report onto a subspace supported on its window.
The local observation function is allowed to depend on the chosen mask. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid.Report

open MeasureTheory ProbabilityTheory Filter QFTInfra.Foundation QFTModel.Ising3D Tiling Mixing

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}
    (e : G.Report) {D : e.Logs} {n : ℕ} {z : ↥(grid G.N G.K)}

/-- A local observable can be averaged over all reveal orders without
losing measurability at any fixed spin input. -/
theorem measurable_increment (σ : SpinConfiguration)
    (hm : ∀ S, Measurable (fun w => ((D n).contrast (timeParameter s.h)).corrected z
      ((gridMask G.N G.M G.K).region S) (σ, w))) :
    Measurable (fun w => e.increment D n z (σ, w)) := by
  simp only [increment, MaskedContrast.correctedIncrement, averageIncrement_apply,
    Fintype.expect_eq_sum_div_card, cellIncrement, Function.comp_apply, Pi.sub_apply]
  exact (Finset.measurable_sum _ fun _ _ => (hm _).sub (hm _)).div_const _

theorem increment_congr {x y : e.Sample n}
    (he : ∀ S, ((D n).contrast (timeParameter s.h)).corrected z
        ((gridMask G.N G.M G.K).region S) x =
      ((D n).contrast (timeParameter s.h)).corrected z ((gridMask G.N G.M G.K).region S) y) :
    e.increment D n z x = e.increment D n z y := by
  apply averageIncrement_congr
  intro S _
  simp only [cellIncrement, Pi.sub_apply, Function.comp_apply, he]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Signals restricted to a local report agree whenever the underlying
sampled spins agree throughout its support window. -/
theorem projection_congr (U : E →ₗᵢ[ℝ] (e.family n).span)
    (k : StableMask (e.family n).span (cellWindow G.N G.M z))
    (hk : ∀ y w, readProjection U (k.select y w) = readProjection U y)
    {σ τ : SpinConfiguration}
    (he : ∀ x ∈ cellWindow G.N G.M z, σ ((G.sampler n).site x) = τ ((G.sampler n).site x)) :
    readProjection U (e.signal n 0 (pattern (G.sites n) σ)) =
      readProjection U (e.signal n 0 (pattern (G.sites n) τ)) := by
  let X := e.signal n 0 (pattern (G.sites n) σ)
  let Y := e.signal n 0 (pattern (G.sites n) τ)
  have hxy : k.select X 0 = k.select Y 0 := by
    apply Subtype.ext
    apply Lp.ext
    simp only [k.select_coe, Submodule.coe_zero]
    filter_upwards [switchInput_apply k.measurable X.val 0, switchInput_apply k.measurable Y.val 0,
      e.signal_ae n 0 σ, e.signal_ae n 0 τ] with x hx hy hσ hτ
    by_cases h : x ∈ cellWindow G.N G.M z
    · rw [hx.1 h, hy.1 h]
      have ht : timeParameter (signedStep s.h 0) = 0 := by simp [timeParameter, signedStep]
      have hs : specialMap 0 x = x := by simp [specialMap, specialDenom, sqLength]
      simp only [X, Y, hσ, hτ, spinSignal, ht, hs, spinValue, he x h]
    · rw [hx.2 h, hy.2 h]
  exact (hk X 0).symm.trans ((congrArg (readProjection U) hxy).trans (hk Y 0))

/-- If each masked local evaluation is a measurable function of the
projected observations, its increment uses only the local spins and
the restriction of the original noise to that window. -/
theorem projected_increment (U : E →ₗᵢ[ℝ] (e.family n).span)
    (k : StableMask (e.family n).span (cellWindow G.N G.M z))
    (hk : ∀ y w, readProjection U (k.select y w) = readProjection U y)
    (A : SpinConfiguration → E)
    (ha : ∀ σ, A σ = readProjection U (e.signal n 0 (pattern (G.sites n) σ)))
    (J : Finset ↥(grid G.N G.K) → E × E → ℝ) (hm : ∀ S, Measurable (J S))
    (hd : ∀ S x, ((D n).contrast (timeParameter s.h)).corrected z
      ((gridMask G.N G.M G.K).region S) x = J S
        (A x.1 + readProjection U x.2.1, readProjection U x.2.2)) :
    Reads (G.sampler n) (cellWindow G.N G.M z) (noiseMean (e.noiseMeasure n) (e.increment D n z)) ∧
    e.LocalNoise k (e.increment D n z) := by
  constructor
  · refine Reads.noiseMean (.of_forall fun w => ?_)
    intro σ τ he
    have hA : A σ = A τ := (ha σ).trans ((e.projection_congr U k hk he).trans (ha τ).symm)
    apply e.increment_congr
    intro S
    simp only [hd, hA]
  · intro σ
    constructor
    · apply e.measurable_increment
      intro S
      simp only [hd]
      exact (hm S).comp (by fun_prop)
    · intro x y w
      apply e.increment_congr
      intro S
      simp only [hd, hk]

/-- A pointwise symmetry of the two original noises induces the same
symmetry of the spin reading, for every spin configuration. -/
theorem mean_increment_symmetry (τ : SpinConfiguration → SpinConfiguration)
    (R : e.Noise n ≃ᵐ e.Noise n) (hR : MeasurePreserving R (e.noiseMeasure n) (e.noiseMeasure n))
    {a : ℝ} (he : ∀ x, e.increment D n z (τ x.1, R x.2) = a * e.increment D n z x)
    (σ : SpinConfiguration) :
    noiseMean (e.noiseMeasure n) (e.increment D n z) (τ σ) =
      a * noiseMean (e.noiseMeasure n) (e.increment D n z) σ := by
  unfold noiseMean
  rw [← hR.integral_comp' (fun w => e.increment D n z (τ σ, w)), ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun w => he (σ, w))

end UniqueCFT.Observation.Spin.AlignedGrid.Report
end
