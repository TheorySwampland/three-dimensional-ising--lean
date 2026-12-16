module

public import UniqueCFT.Conformal.Probe.Experiment
public import UniqueCFT.Conformal.Probe.Uniform
import Mathlib.Tactic.Positivity

/-! Local logarithmic deformation estimate from the spatial window,
separated derivative estimates, and high moments on a finite experiment.
Neither conditional weak limits nor an infinite-dimensional Gaussian
reference measure are used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Mixture.LocalExperiment

open MeasureTheory Filter Probe Collision

variable {X I ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype I]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  {μ : Measure X} [μ.IsAddHaarMeasure] {U : Set X} [IsFiniteMeasure (μ.restrict U)]
  {ν : Measure X} [SigmaFinite ν]
  {l : Filter ι} {E B F Ω Ω' κ : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℝ (B i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, Fintype (Ω i)] [∀ i, Fintype (Ω' i)] [∀ i, Fintype (κ i)]
  [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)]
  [∀ i, MeasurableSpace (B i)] [∀ i, BorelSpace (B i)] [∀ i, FiniteDimensional ℝ (B i)]
  [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)] [∀ i, FiniteDimensional ℝ (F i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  (e : ∀ i, LocalExperiment (E i) (B i) (F i) (Ω i) (Ω' i))
  {ξ : ∀ i, Ω i → X → ℝ} {h : ι → ℝ} {axis : I → X}
  {g : X → ℝ → X} {v : ℝ → X → I → ℝ} {u w : X → ℝ}
  {s : Regime} {H J C c K W t M δ p P : ℝ}

/-- The same H bounds the velocity in the collision estimate and the
change in the magnetic weights. All the constants on the right are
explicit and independent of the microscopic index. -/
theorem log_change_of_kernels {u w : ι → X → ℝ}
    (b : ∀ i, OrthonormalBasis (κ i) ℝ (F i))
    (hest : KernelEstimates l (fun i => (e i).outsideLaw) (fun i => (e i).prior)
      ξ μ ν U h axis g v s H J C c K)
    (hw : 1 ≤ W) (hH : 0 ≤ H)
    (hu : ∀ᶠ i in l, ∀ᵐ x ∂μ.restrict U, |u i x| ≤ W)
    (hv : ∀ᶠ i in l, ∀ᵐ x ∂μ.restrict U, |w i x| ≤ W)
    (hd : ∀ᶠ i in l, ∀ᵐ x ∂μ.restrict U, |u i x - w i x| ≤ H)
    (hsp : ∀ᶠ i in l, (e i).Spatial (μ.restrict U)
      (profile (ξ i) g (u i) 0) (profile (ξ i) g (w i) 1))
    (hr : (2 * W) ^ 2 * kernelRatio s J C < 1)
    (ht : 1 < t) (hM : 0 ≤ M) (hδ : 0 < δ) (hδ' : δ < 1) (hp : 4 / δ ≤ p)
    (hamp : ∀ᶠ i in l, RpowBound (e i).reference ((e i).firstAt t) 2 M ∧
      RpowBound (e i).reference ((e i).lastAt t) 2 M)
    (hm : ∀ᶠ i in l, RpowBound (e i).reference (e i).first (-p) P ∧
      RpowBound (e i).reference (e i).last (-p) P ∧
      RpowBound (e i).reference (e i).input p P) :
    LimL2Bound l (fun i => (e i).inputLaw)
      (fun i y => Real.log (density (e i).p (e i).T y) -
        Real.log (density (e i).p (e i).S y))
      (logMomentFactor δ (1 + P) *
        (Real.sqrt (2 * (1 + kernelFactor s (Fintype.card I)) /
          (1 - (2 * W) ^ 2 * kernelRatio s J C)) * H) ^ (1 - δ)) := by
  let A := 2 * (1 + kernelFactor s (Fintype.card I))
  let r := (2 * W) ^ 2 * kernelRatio s J C
  have hA : 0 ≤ A := by unfold A kernelFactor; positivity
  have hr₀ : 0 ≤ r := mul_nonneg (sq_nonneg _) (mul_nonneg hest.jacobian (sq_nonneg _))
  have hcoef (n : ℕ) : ∀ q > A * H ^ 2 * r ^ n * n.factorial, ∀ᶠ i in l,
      (e i).discrepancy (b i) n ≤ q :=
    hest.coefficient (fun i => (e i).measurable_prior) (fun i => (e i).prior_nonneg)
      (fun i => (e i).prior_sum) hw hH hu hv hd
      (hsp.mono fun i hi => (e i).discrepancy_coefficient hi (b i) n)
  have hθ : (t ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ ht (by decide))
  have hD := mul_nonneg (Real.sqrt_nonneg (A / (1 - r))) hH
  have hs : A * H ^ 2 / (1 - r) ≤ (Real.sqrt (A / (1 - r)) * H) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hA (sub_nonneg.mpr hr.le)), div_mul_eq_mul_div]
  have hd' := LimL2Bound.of_tensor_estimates (mul_nonneg zero_le_two hM)
    (inv_nonneg.mpr (sq_nonneg t)) hθ (mul_nonneg hA (sq_nonneg H)) hr₀ hr hD hs
    (hamp.mono fun i hi => (e i).tensorEstimate (b i) ht hi.1 hi.2) hcoef
  exact hd'.log_density_change_joint hδ hδ' hp hD
    (hm.mono fun i hi => (e i).localMoments hi.1 hi.2.1 hi.2.2)
    (Eventually.of_forall fun i => (e i).split_input)
    (Eventually.of_forall fun i => Eventually.of_forall (e i).factor_pos)
    (Eventually.of_forall fun i => Eventually.of_forall (e i).first_factor)
    (Eventually.of_forall fun i => Eventually.of_forall (e i).last_factor)

/-- Fixed-profile specialization. -/
theorem log_change_of_kernel
    (b : ∀ i, OrthonormalBasis (κ i) ℝ (F i))
    (hest : KernelEstimates l (fun i => (e i).outsideLaw) (fun i => (e i).prior)
      ξ μ ν U h axis g v s H J C c K)
    (hw : 1 ≤ W) (hH : 0 ≤ H)
    (hu : ∀ᵐ x ∂μ.restrict U, |u x| ≤ W) (hv : ∀ᵐ x ∂μ.restrict U, |w x| ≤ W)
    (hd : ∀ᵐ x ∂μ.restrict U, |u x - w x| ≤ H)
    (hsp : ∀ᶠ i in l, (e i).Spatial (μ.restrict U)
      (profile (ξ i) g u 0) (profile (ξ i) g w 1))
    (hr : (2 * W) ^ 2 * kernelRatio s J C < 1)
    (ht : 1 < t) (hM : 0 ≤ M) (hδ : 0 < δ) (hδ' : δ < 1) (hp : 4 / δ ≤ p)
    (hamp : ∀ᶠ i in l, RpowBound (e i).reference ((e i).firstAt t) 2 M ∧
      RpowBound (e i).reference ((e i).lastAt t) 2 M)
    (hm : ∀ᶠ i in l, RpowBound (e i).reference (e i).first (-p) P ∧
      RpowBound (e i).reference (e i).last (-p) P ∧
      RpowBound (e i).reference (e i).input p P) :
    LimL2Bound l (fun i => (e i).inputLaw)
      (fun i y => Real.log (density (e i).p (e i).T y) -
        Real.log (density (e i).p (e i).S y))
      (logMomentFactor δ (1 + P) *
        (Real.sqrt (2 * (1 + kernelFactor s (Fintype.card I)) /
          (1 - (2 * W) ^ 2 * kernelRatio s J C)) * H) ^ (1 - δ)) :=
  log_change_of_kernels e (u := fun _ => u) (w := fun _ => w) b hest hw hH
    (Eventually.of_forall fun _ => hu) (Eventually.of_forall fun _ => hv)
    (Eventually.of_forall fun _ => hd) hsp hr ht hM hδ hδ' hp hamp hm

end UniqueCFT.Observation.Mixture.LocalExperiment
end
