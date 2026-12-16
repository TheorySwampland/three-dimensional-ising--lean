module

public import UniqueCFT.Conformal.Probe.Density
public import UniqueCFT.Observation.MixtureLimit
import Mathlib.Tactic.Positivity

/-! From a spatial realization of the local experiment to the log
variation under its actual input law. In particular, the probe
calculation uses the actual exterior distribution. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Mixture.LocalExperiment

open MeasureTheory Filter Probe

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

section Realization

variable {E B F Ω Ω' κ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [Fintype Ω] [Fintype Ω'] [Fintype κ] (e : LocalExperiment E B F Ω Ω')

/-- The two spatial profiles realize the interior signals in the common
observation space at one mesh. -/
structure Spatial (μ : Measure X) (ξ η : Ω → X → ℝ) : Prop where
  first_measurable : ∀ i, Measurable (ξ i)
  last_measurable : ∀ i, Measurable (η i)
  first : Pairing μ (interiorSignal e.L e.S) (interiorSignal e.L e.S) ξ ξ
  mixed : Pairing μ (interiorSignal e.L e.S) (interiorSignal e.L e.T) ξ η
  last : Pairing μ (interiorSignal e.L e.T) (interiorSignal e.L e.T) η η

variable [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [SigmaFinite μ]
  {ξ η : Ω → X → ℝ}

/-- The resulting spatial coefficient in the moment series. -/
theorem discrepancy_coefficient (h : e.Spatial μ ξ η)
    (b : OrthonormalBasis κ ℝ F) (n : ℕ) :
    Coefficient (e.outsideLaw.prod (Measure.pi (fun _ => μ)))
      (difference e.prior e.prior ξ η n) (e.discrepancy b n) :=
  Coefficient.of_pairing h.first h.mixed h.last b
    e.measurable_prior e.prior_nonneg e.prior_sum h.first_measurable
    e.measurable_prior e.prior_nonneg e.prior_sum h.last_measurable n

theorem discrepancy_eq_integral (h : e.Spatial μ ξ η)
    (b : OrthonormalBasis κ ℝ F) (n : ℕ) :
    e.discrepancy b n = ∫ z, difference e.prior e.prior ξ η n z ^ 2
      ∂e.outsideLaw.prod (Measure.pi (fun _ => μ)) :=
  (e.discrepancy_coefficient h b n).eq

end Realization

section Limit

variable [IsFiniteMeasure μ]
  {ι : Type*} {l : Filter ι} {E B F Ω Ω' κ : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℝ (B i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, Fintype (Ω i)] [∀ i, Fintype (Ω' i)] [∀ i, Fintype (κ i)]
  [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)]
  [∀ i, MeasurableSpace (B i)] [∀ i, BorelSpace (B i)] [∀ i, FiniteDimensional ℝ (B i)]
  [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)] [∀ i, FiniteDimensional ℝ (F i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  (e : ∀ i, LocalExperiment (E i) (B i) (F i) (Ω i) (Ω' i))
  {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)]
  {ξ η : ∀ i, Ω i → X → ℝ} {t M A r H δ p K : ℝ}

/-- Local deformation bound from finite tests of the spatial kernels.
No literal limsup or common exterior state space is required. -/
theorem log_change_of_spatial_tests
    (b : ∀ i, OrthonormalBasis (κ i) ℝ (F i))
    (ht : 1 < t) (hM : 0 ≤ M) (hA : 0 ≤ A) (hr : 0 ≤ r) (hr' : r < 1) (hH : 0 ≤ H)
    (hδ : 0 < δ) (hδ' : δ < 1) (hp : 4 / δ ≤ p)
    (hamp : ∀ᶠ i in l, RpowBound (e i).reference ((e i).firstAt t) 2 M ∧
      RpowBound (e i).reference ((e i).lastAt t) 2 M)
    (hsp : ∀ᶠ i in l, (e i).Spatial μ (ξ i) (η i))
    (htest : ∀ n, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∃ ν : Measure (W n),
      IsProbabilityMeasure ν ∧ Tested ((e i).outsideLaw.prod (Measure.pi (fun _ => μ))) ν
        (difference (e i).prior (e i).prior (ξ i) (η i) n)
        (A * H ^ 2 * r ^ n * n.factorial) ε)
    (hm : ∀ᶠ i in l, RpowBound (e i).reference (e i).first (-p) K ∧
      RpowBound (e i).reference (e i).last (-p) K ∧
      RpowBound (e i).reference (e i).input p K) :
    LimL2Bound l (fun i => (e i).inputLaw)
      (fun i y => Real.log (density (e i).p (e i).T y) -
        Real.log (density (e i).p (e i).S y))
      (logMomentFactor δ (1 + K) * (Real.sqrt (A / (1 - r)) * H) ^ (1 - δ)) := by
  have hθ : (t ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ ht (by decide))
  have hD := mul_nonneg (Real.sqrt_nonneg (A / (1 - r))) hH
  have hs : A * H ^ 2 / (1 - r) ≤ (Real.sqrt (A / (1 - r)) * H) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hA (sub_nonneg.mpr hr'.le)), div_mul_eq_mul_div]
  have hvol (n : ℕ) : ∃ M' : ℝ, 0 ≤ M' ∧ ∀ᶠ i in l,
      ((e i).outsideLaw.prod (Measure.pi (fun _ : Fin n => μ))).real Set.univ ≤ M' := by
    refine ⟨(Measure.pi (fun _ : Fin n => μ)).real Set.univ,
      ENNReal.toReal_nonneg, Eventually.of_forall fun i => ?_⟩
    rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul]
    exact le_rfl
  have hd := density_bound (mul_nonneg zero_le_two hM) (inv_nonneg.mpr (sq_nonneg t))
    hθ (mul_nonneg hA (sq_nonneg H)) hr hr' hD hs
    (hamp.mono fun i hi => (e i).tensorEstimate (b i) ht hi.1 hi.2) hvol
    (fun n => hsp.mono fun i hi => (e i).discrepancy_coefficient hi (b i) n) htest
  exact hd.log_density_change_joint hδ hδ' hp hD
    (hm.mono fun i h => (e i).localMoments h.1 h.2.1 h.2.2)
    (Eventually.of_forall fun i => (e i).split_input)
    (Eventually.of_forall fun i => Eventually.of_forall (e i).factor_pos)
    (Eventually.of_forall fun i => Eventually.of_forall (e i).first_factor)
    (Eventually.of_forall fun i => Eventually.of_forall (e i).last_factor)

end Limit

end UniqueCFT.Observation.Mixture.LocalExperiment
end
