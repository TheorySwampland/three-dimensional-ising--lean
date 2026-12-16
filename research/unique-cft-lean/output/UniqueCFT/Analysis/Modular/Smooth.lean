module

public import UniqueCFT.Analysis.Modular.Realization
public import UniqueCFT.Analysis.Modular.Exchange
public import UniqueCFT.Analysis.Modular.Analytic.Core
public import UniqueCFT.Analysis.Modular.Analytic.Reflection
public import UniqueCFT.Analysis.Modular.Gaussian.Wave
public import UniqueCFT.Analysis.Modular.Gaussian.Orbit

/-! The Gaussian vacuum vectors have bounded representatives throughout
complex modular time. Their strip estimates, exchange identity, reflection,
and unitary orbits furnish the required smooth core. No modular invariance
or conjugation property of the algebra has been assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Complex
open scoped ComplexConjugate Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω : E} {A : E →L[ℂ] E}

theorem lift_zero_wave (S : StandardSubspace E) : lift S (waveMap 0) = zeroOperator S :=
  lift_real S continuous_zeroWave.continuousOn (fun s => (zeroWave_eq s.val).symm)

/-- For every self-adjoint algebra element construct an entire operator
family representing the smoothed vacuum vectors. -/
theorem smooth_family (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (hA : A ∈ M) (ha : IsSelfAdjoint A) :
    ∃ Y, SmoothFamily h h' Y ∧ Y 0 Ω = zeroOperator (standard h h') (A Ω) := by
  let T := standard h h'
  choose Y hY hb he using wave_representative h h' hA ha
  have hx := selfAdjoint_mem hA ha Ω
  have hadj := adjoint_family h h' hx hY he
  have hy : Y 0 Ω = zeroOperator T (A Ω) := by rw [he, lift_zero_wave]
  let W := (ContinuousLinearMap.apply ℂ E (A Ω)).comp (liftLinear T)
  have hw (z : ℂ) : Y z Ω = W (waveMap z) := he z
  have hl (r : ℝ) (hr : 0 ≤ r) :
      ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.re| ≤ r → ‖Y z Ω‖ ≤ C := by
    obtain ⟨c,hc,hb'⟩ := waveMap_bound r hr
    refine ⟨(‖W‖ + 1) * c, by positivity, fun z hz => ?_⟩
    rw [hw]
    exact (W.le_opNorm _).trans (mul_le_mul (by linarith) (hb' z hz) (norm_nonneg _) (by positivity))
  refine ⟨Y, ⟨⟨hY, ?_, ?_, hl, ?_, kms_family h h' hx hY he⟩, hadj, ?_, ?_⟩, hy⟩
  · intro r hr
    obtain ⟨C,hC,hco⟩ := Contour.weight_cost r hr
    refine ⟨C * (‖A‖ + 1), by positivity, fun z hz => (hb z).trans ?_⟩
    rw [mul_right_comm C]
    exact mul_le_mul_of_nonneg_right (hco z hz) (by positivity)
  · simp_rw [hw]
    exact W.differentiable.comp differentiable_waveMap
  · intro r hr
    obtain ⟨C,hC,hco⟩ := hl r hr
    refine ⟨C, hC, fun z hz => ?_⟩
    rw [hadj]
    exact hco _ (by simpa using hz)
  · intro t
    rw [he, he, motion_wave]
  · rw [hy, he]
    exact polar_zeroOperator (S := T) hx

/-- Every concrete algebra with a cyclic and separating vector has a
real smooth core for its canonical modular group. -/
theorem smoothCore (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) : SmoothCore h h' :=
  smoothCore_of_wave h h' (fun _ hA ha => smooth_family h h' hA ha)

end UniqueCFT.Modular
end
