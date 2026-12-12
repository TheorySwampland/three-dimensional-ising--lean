module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Lattice
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! The cubic-lattice magnetization, deterministic field units and variance normalization. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom Filter MeasureTheory
open scoped BigOperators Topology

/-- A real Schwartz test on Euclidean three-space. -/
abbrev RealTest : Type := SchwartzMap (Point 2) ℝ

/-- Real tempered distributions with the topology of uniform convergence on bounded sets. -/
abbrev TemperedField : Type := StrongDual ℝ RealTest

instance : MeasurableSpace TemperedField := borel TemperedField
instance : BorelSpace TemperedField := ⟨rfl⟩

/-- Probability laws on the strong Schwartz dual, with weak convergence of measures. -/
abbrev FieldLaw : Type := ProbabilityMeasure TemperedField

/-- One spin contributes its cell volume times a signed Dirac mass at its physical position. -/
def spinAtom (a : ℝ) (σ : SpinConfiguration) (x : Site) : TemperedField :=
  (a ^ 3 * spinValue σ x) •
    (BoundedContinuousFunction.evalCLM ℝ (latticePoint a x)).comp
      (SchwartzMap.toBoundedContinuousFunctionCLM ℝ (Point 2) ℝ)

/-- The unnormalized magnetization as a distribution-valued lattice sum. -/
def rawMagnetization (a : ℝ) (σ : SpinConfiguration) : TemperedField :=
  ∑' x, spinAtom a σ x

/-- A positive deterministic multiplier of the lattice magnetization field at one cutoff. -/
abbrev FieldUnit : Type := {c : ℝ // 0 < c}

/-- The lattice sum converges to its stated value and defines a measurable random distribution. -/
def IsMagnetizationAtMesh (a : ℝ) : Prop :=
  (∀ σ, HasSum (spinAtom a σ) (rawMagnetization a σ)) ∧ Measurable (rawMagnetization a)

/-- The pushforward of the spin law by magnetization in the chosen field units. -/
def rescaledFieldLaw (ν : ProbabilityMeasure SpinConfiguration) (a : ℝ) (c : FieldUnit) : FieldLaw :=
  ν.map (fun σ => (c : ℝ) • rawMagnetization a σ)

/-- Multiplying the measurable lattice magnetization by a deterministic field unit is measurable. -/
theorem IsMagnetizationAtMesh.measurable_smul {a : ℝ} (h : IsMagnetizationAtMesh a) (c : FieldUnit) :
    Measurable (fun σ => (c : ℝ) • rawMagnetization a σ) :=
  (continuous_const_smul (c : ℝ)).measurable.comp h.2

/-- A nonnegative nonzero Schwartz probe used to set the amplitude of the magnetization field. -/
structure NormalizationProbe where
  /-- Reference smearing at which the rescaled magnetization has unit variance. -/
  test : RealTest
  nonnegative : ∀ x, 0 ≤ test x
  nonzero : test ≠ 0

/-- A smooth bump equal to one at the origin supplies a normalization probe. -/
instance : Nonempty NormalizationProbe := by
  let b : ContDiffBump (0 : Point 2) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨⟨b.hasCompactSupport.toSchwartzMap b.contDiff, b.nonneg', ?_⟩⟩
  intro h
  have hz := congrArg (fun f : RealTest => f 0) h
  change b 0 = 0 at hz
  have hb : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  exact zero_ne_one (hz.symm.trans hb)

/-- Root second moment of the probe, equal to its standard deviation in the zero-field state. -/
def normalization (ν : ProbabilityMeasure SpinConfiguration) (p : NormalizationProbe)
    (a : ℝ) : ℝ :=
  Real.sqrt (∫ σ, (rawMagnetization a σ p.test) ^ 2 ∂ν.toMeasure)

/-- The magnetization in units of the standard deviation of the probe.
For sufficiently fine positive meshes the normalization is strictly positive. -/
def normalizedMagnetization (ν : ProbabilityMeasure SpinConfiguration) (p : NormalizationProbe)
    (a : ℝ) (σ : SpinConfiguration) : TemperedField :=
  (normalization ν p a)⁻¹ • rawMagnetization a σ

/-- Changing the probe rescales every field configuration at the same mesh by one constant. -/
theorem normalizedMagnetization_changeProbe (ν : ProbabilityMeasure SpinConfiguration)
    (p q : NormalizationProbe) (a : ℝ) (σ : SpinConfiguration)
    (hp : 0 < normalization ν p a) (hq : 0 < normalization ν q a) :
    normalizedMagnetization ν q a σ =
      (normalization ν p a / normalization ν q a) • normalizedMagnetization ν p a σ := by
  unfold normalizedMagnetization
  rw [smul_smul]
  congr 1
  field_simp

/-- The probability law induced by the canonical normalized magnetization at one mesh. -/
def probeFieldLaw (ν : ProbabilityMeasure SpinConfiguration) (p : NormalizationProbe) (a : ℝ) : FieldLaw :=
  ν.map (normalizedMagnetization ν p a)

/-- The field is centered and has unit second moment at the normalization probe. -/
def IsVarianceNormalized (p : NormalizationProbe) (μ : FieldLaw) : Prop :=
  (∀ f : RealTest, Integrable (fun ω : TemperedField => ω f) μ.toMeasure ∧
    (∫ ω, ω f ∂μ.toMeasure) = 0) ∧
  Integrable (fun ω : TemperedField => (ω p.test) ^ 2) μ.toMeasure ∧
  (∫ ω, (ω p.test) ^ 2 ∂μ.toMeasure) = 1

/-- Regular variation of the standard deviation at vanishing mesh. -/
def HasScalingExponent (ν : ProbabilityMeasure SpinConfiguration) (p : NormalizationProbe)
    (Δ : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → Tendsto (fun a => normalization ν p (r * a) / normalization ν p a)
    (𝓝[>] 0) (𝓝 (r ^ Δ))

/-- A ratio at a single nonunit scale determines the regular-variation exponent. -/
theorem HasScalingExponent.unique
    {ν : ProbabilityMeasure SpinConfiguration} {p : NormalizationProbe} {Δ Δ' : ℝ}
    (h : HasScalingExponent ν p Δ) (h' : HasScalingExponent ν p Δ') : Δ = Δ' := by
  exact (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2) (by norm_num)).mp
    (tendsto_nhds_unique (h 2 (by norm_num)) (h' 2 (by norm_num)))

/-- A finite positive leading amplitude for the standard deviation. -/
def HasPowerNormalization (ν : ProbabilityMeasure SpinConfiguration) (p : NormalizationProbe)
    (Δ amplitude : ℝ) : Prop :=
  0 < amplitude ∧
    Tendsto (fun a => normalization ν p a / a ^ Δ) (𝓝[>] 0) (𝓝 amplitude)

/-- A nonzero pure-power amplitude implies the corresponding scale-ratio law. -/
theorem HasPowerNormalization.hasScalingExponent
    {ν : ProbabilityMeasure SpinConfiguration} {p : NormalizationProbe} {Δ amplitude : ℝ}
    (h : HasPowerNormalization ν p Δ amplitude) : HasScalingExponent ν p Δ := by
  intro r hr
  have hmul : Tendsto (fun a : ℝ => r * a) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_const_nhds (x := r)).mul
        (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0)] with a ha
      exact mul_pos hr ha
  have hratio := ((h.2.comp hmul).div h.2 h.1.ne').mul_const (r ^ Δ)
  apply Tendsto.congr' _ (show Tendsto _ _ (𝓝 (r ^ Δ)) by simpa [h.1.ne'] using hratio)
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0)] with a ha
  rw [Real.mul_rpow hr.le (le_of_lt ha)]
  have h₁ := Real.rpow_pos_of_pos hr Δ
  have h₂ := Real.rpow_pos_of_pos ha Δ
  by_cases hz : normalization ν p a = 0
  · simp [hz]
  · field_simp

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
