module

public import UniqueCFT.Lattice.Even.Readout

/-! An L² comparison of two lattice observations. They may use unrelated
samplers and different bounded test weights converging to the same test.
Both observations are evaluated on the very same spin configuration. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sampling

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

/-- A sequence of measurable bounded weights converging pointwise to f.
The sampled value of f and the exact continuum weight are two examples. -/
structure Weights (f : Point 2 → ℝ) where
  weight : ℕ → Point 2 → ℝ
  bound : ℝ
  measurable : ∀ n, Measurable (weight n)
  bounded : ∀ n x, |weight n x| ≤ bound
  convergence : ∀ x, Tendsto (fun n => weight n x) atTop (𝓝 (f x))

def exactWeights (f : RealTest) : Weights f where
  weight _ := f
  bound := ‖f.toBoundedContinuousFunction‖
  measurable _ := f.continuous.measurable
  bounded _ x := f.toBoundedContinuousFunction.norm_coe_le_norm x
  convergence _ := tendsto_const_nhds

variable {mesh : ℕ → ℝ}

def sampledWeights (hm : IsVanishingMesh mesh) (P : ∀ n, Grid (mesh n)) (f : RealTest) :
    Weights f where
  weight n x := f (latticePoint (mesh n) ((P n).site x))
  bound := ‖f.toBoundedContinuousFunction‖
  measurable n := f.continuous.measurable.comp
    ((measurable_of_countable (latticePoint (mesh n))).comp (P n).measurable)
  bounded _ _ := f.toBoundedContinuousFunction.norm_coe_le_norm _
  convergence x := (f.continuous.tendsto x).comp (tendsto_site hm P x)

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {K : CorrelationKernel}
    {R : ℝ} {f g : Point 2 → ℝ}

/-- A common limit for all choices of the two sampling rules. -/
theorem tendsto_readout_mul (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) (hR : 0 < R)
    (P Q : ∀ n, Grid (mesh n)) (u : Weights f) (v : Weights g) :
    Tendsto (fun n => ∫ σ, readout ν p (P n) R (u.weight n) σ *
      readout ν p (Q n) R (v.weight n) σ ∂ν.val.toMeasure) atTop
      (𝓝 (∫ z, f z.1 * g z.2 * limitPair K z.1 z.2 ∂(localVolume R).prod (localVolume R))) := by
  have hw (n) (z : Point 2 × Point 2) :
      |u.weight n z.1 * v.weight n z.2| ≤ u.bound * v.bound := by
    rw [abs_mul]
    exact mul_le_mul (u.bounded _ _) (v.bounded _ _) (abs_nonneg _)
      ((abs_nonneg _).trans (u.bounded n z.1))
  refine (tendsto_pair_integral (ν := ν) hμ hK hR P Q
    (fun n z => u.weight n z.1 * v.weight n z.2) (fun z => f z.1 * g z.2)
    (fun n => ((u.measurable n).comp measurable_fst).mul ((v.measurable n).comp measurable_snd))
    hw (fun z => (u.convergence z.1).mul (v.convergence z.2))).congr'
      (Eventually.of_forall fun n => ?_)
  exact (integral_readout_mul ν p (P n) (Q n) R (u.measurable n) (v.measurable n)
    (u.bounded n) (v.bounded n)).symm

/-- Strong mean-square approximation, with no independence assumption. -/
theorem tendsto_readout_difference_sq (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) (hR : 0 < R)
    (P Q : ∀ n, Grid (mesh n)) (u v : Weights f) :
    Tendsto (fun n => ∫ σ, (readout ν p (P n) R (u.weight n) σ -
      readout ν p (Q n) R (v.weight n) σ) ^ 2 ∂ν.val.toMeasure) atTop (𝓝 0) := by
  have h₁ := (tendsto_readout_mul (ν := ν) hμ hK hR P P u u).sub
    (tendsto_readout_mul (ν := ν) hμ hK hR P Q u v)
  have h₂ := (tendsto_readout_mul (ν := ν) hμ hK hR Q Q v v).sub
    (tendsto_readout_mul (ν := ν) hμ hK hR Q P v u)
  have ht := h₁.add h₂
  simp only [sub_self, add_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  have hi (P Q : Grid (mesh n)) (u v : Weights f) :=
    integrable_readout_mul ν p P Q R (u.measurable n) (v.measurable n) (u.bounded n) (v.bounded n)
  rw [← integral_sub (hi _ _ u u) (hi _ _ u v),
    ← integral_sub (hi _ _ v v) (hi _ _ v u),
    ← integral_add ((hi _ _ u u).sub' (hi _ _ u v)) ((hi _ _ v v).sub' (hi _ _ v u))]
  exact integral_congr_ae (Eventually.of_forall fun σ => by ring)

end UniqueCFT.Sampling
end
