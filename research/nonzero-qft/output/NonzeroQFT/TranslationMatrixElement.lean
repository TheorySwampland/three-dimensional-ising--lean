module

public import NonzeroQFT.TranslationOperator
public import NonzeroQFT.SpectralPacketMatrixMeasure
import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! # Matrix elements of the closed real translation calculus

The cone measure of a polynomial vector represents the inner products of all
its translates in the closed symbol span, including translations at interior
complex displacements.
-/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.TranslationCalculus

open MeasureTheory
open scoped BoundedContinuousFunction InnerProductSpace

/-- The Gram representation on individual translations extends to pairs of symbols
in their closed complex span, with the same finite measure for the entire span. -/
theorem inner_extend_eq_integral {G X H : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : G → X →ᵇ ℂ) (T : G → H →L[ℂ] H)
    (hbound : ∀ c : G →₀ ℂ, ‖Finsupp.linearCombination ℂ T c‖ ≤
      ‖Finsupp.linearCombination ℂ φ c‖) (v : H) (σ : FiniteMeasure X)
    (hρ : ∀ g h, inner ℂ (T g v) (T h v) = ∫ x, star (φ g x) * φ h x ∂σ.toMeasure)
    (f g : SymbolSpace φ) :
    inner ℂ (extend φ T f v) (extend φ T g v) = ∫ x, star (f.val x) * g.val x ∂σ.toMeasure := by
  let L := BoundedContinuousFunction.toLp (E := ℂ) 2 σ.toMeasure ℂ
  have hL (a b : X →ᵇ ℂ) : ⟪L a, L b⟫_ℂ = ∫ x, star (a x) * b x ∂σ.toMeasure := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 σ.toMeasure ℂ a,
      BoundedContinuousFunction.coeFn_toLp 2 σ.toMeasure ℂ b] with x ha hb
    rw [RCLike.inner_apply', ha, hb]
    rfl
  have hGram (a b : G) : ⟪T a v, T b v⟫_ℂ = ⟪L (φ a), L (φ b)⟫_ℂ :=
    (hρ a b).trans (hL _ _).symm
  rw [← hL]
  refine (denseRange_linearCombination φ).induction_on₂ ?_ ?_ f g
  · have hT : Continuous fun f : SymbolSpace φ => extend φ T f v :=
      (ContinuousLinearMap.apply ℂ H v).continuous.comp (extend φ T).continuous
    have hC : Continuous fun f : SymbolSpace φ => L f.val := L.continuous.comp continuous_subtypeVal
    exact isClosed_eq ((hT.comp continuous_fst).inner (hT.comp continuous_snd))
      ((hC.comp continuous_fst).inner (hC.comp continuous_snd))
  · intro c d
    simp only [extend_linearCombination φ T hbound, coe_linearCombination]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_apply, smul_apply,
      map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hGram]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.TranslationCalculus

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open MeasureTheory Set NonzeroQFT
open scoped BoundedContinuousFunction InnerProductSpace NNReal

variable (ν : CriticalState) (p : NormalizationProbe) {a : ℕ → ℝ} {μ : FieldLaw}
    (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a) (hm : ProbeMomentsConverge ν p a μ)
    (j : Fin 3)

local notation "D" => datum_of_tangent ν p ha hw hm (coordinateFieldMirror j)
local notation "T" => tangentRealTranslation ν p ha hw hm j
local notation "Tbound" => tangentRealTranslation_combination_bound ν p ha hw hm j
local notation "P₂" => EuclideanSpace ℝ (Fin 2)

/-- The joint measure of a polynomial controls its Gram form for all symbols in the
closed span of the real translations. -/
theorem exists_tangentTranslationCalculus_polynomial_gram_measure
    (P : Word (coordinateFieldMirror j) →₀ ℂ) :
    ∃ σ : FiniteMeasure coordinateSpectralCone,
      σ.toMeasure.real univ = ‖(polynomial D P : Hilbert D)‖ ^ 2 ∧
      ∀ f g : translationSymbolSpan,
        ⟪TranslationCalculus.extend realTranslationSymbol T f (polynomial D P : Hilbert D),
          TranslationCalculus.extend realTranslationSymbol T g (polynomial D P : Hilbert D)⟫_ℂ =
        ∫ q, star (f.val q) * g.val q ∂σ.toMeasure := by
  obtain ⟨σ, hmass, hσ⟩ := exists_tangentRealTranslation_gram_measure ν p ha hw hm j P
  exact ⟨σ, hmass, TranslationCalculus.inner_extend_eq_integral realTranslationSymbol T Tbound
    (polynomial D P : Hilbert D) σ hσ⟩

/-- One cone measure gives every pair of interior complex translation matrix elements.
The first exponential is conjugated, as required by the OS inner product. -/
theorem exists_tangentTranslationOperator_polynomial_pair_measure
    (P : Word (coordinateFieldMirror j) →₀ ℂ) :
    ∃ σ : FiniteMeasure coordinateSpectralCone,
      σ.toMeasure.real univ = ‖(polynomial D P : Hilbert D)‖ ^ 2 ∧
      ∀ z w : Fin 3 → ℂ, 0 < coordinateTubeMargin 0 z → 0 < coordinateTubeMargin 0 w →
        ⟪tangentTranslationOperator ν p ha hw hm j z (polynomial D P : Hilbert D),
          tangentTranslationOperator ν p ha hw hm j w (polynomial D P : Hilbert D)⟫_ℂ =
          ∫ q, star (Complex.exp (spectralTubeExponent z q.val)) *
            Complex.exp (spectralTubeExponent w q.val) ∂σ.toMeasure := by
  obtain ⟨σ, hmσ, hσ⟩ := exists_tangentTranslationCalculus_polynomial_gram_measure ν p ha hw hm j P
  refine ⟨σ, hmσ, fun z w hz hw' => ?_⟩
  simpa only [tangentTranslationOperator,
    translationSymbolValue_coe (spectralTubeMultiplier_mem_closedSpan hz),
    translationSymbolValue_coe (spectralTubeMultiplier_mem_closedSpan hw'),
    spectralTubeMultiplier_apply hz.le, spectralTubeMultiplier_apply hw'.le]
    using hσ (translationSymbolValue z) (translationSymbolValue w)

/-- The interior complex translation coefficient of a polynomial is the tube
transform of its real energy–momentum law. -/
theorem inner_tangentTranslationOperator_polynomial_eq_spectralTubeTransform
    (P : Word (coordinateFieldMirror j) →₀ ℂ) (ρ : FiniteMeasure (ℝ × P₂))
    (hcone : ρ.toMeasure.support ⊆ coordinateSpectralCone)
    (hρ : ∀ (t : ℝ≥0) (y : P₂),
      gram (kernel μ (coordinateFieldMirror j)) P
        (action (translationWord (coordinate_packetNormal j) (coordinatePacketTransverse j)
          (coordinatePacketTransverse_reflect j) t y) P) = packetEnergyFourier ρ t y)
    {z : Fin 3 → ℂ} (hz : 0 < coordinateTubeMargin 0 z) :
    ⟪(polynomial D P : Hilbert D),
      tangentTranslationOperator ν p ha hw hm j z (polynomial D P : Hilbert D)⟫_ℂ =
    spectralTubeTransform ρ.toMeasure z := by
  let σ : FiniteMeasure coordinateSpectralCone :=
    ⟨ρ.toMeasure.comap Subtype.val, by infer_instance⟩
  have hs : ∀ᵐ q ∂ρ.toMeasure, q ∈ coordinateSpectralCone :=
    Filter.mem_of_superset ρ.toMeasure.support_mem_ae hcone
  let v : Hilbert D := polynomial D P
  have hcalc := TranslationCalculus.inner_extend_eq_integral realTranslationSymbol T Tbound
    v σ (tangentRealTranslation_gram_of_energy_measure ν p ha hw hm j P ρ hcone hρ)
    (TranslationCalculus.symbol realTranslationSymbol 0) (translationSymbolValue z)
  have hunit : TranslationCalculus.extend realTranslationSymbol T
      (TranslationCalculus.symbol realTranslationSymbol 0) = ContinuousLinearMap.id ℂ (Hilbert D) := by
    have h := tangentTranslationOperator_real ν p ha hw hm j (0 : RealTranslation)
    rw [tangentTranslationOperator, translationSymbolValue_real, tangentRealTranslation_zero] at h
    exact h
  rw [hunit, ContinuousLinearMap.id_apply] at hcalc
  change ⟪v, tangentTranslationOperator ν p ha hw hm j z v⟫_ℂ = _ at hcalc
  rw [hcalc]
  simp only [TranslationCalculus.coe_symbol, realTranslationSymbol_zero,
    one_apply, star_one, one_mul,
    translationSymbolValue_coe (spectralTubeMultiplier_mem_closedSpan hz)]
  simp_rw [spectralTubeMultiplier_apply hz.le]
  change (∫ q : coordinateSpectralCone, Complex.exp (spectralTubeExponent z q.val)
    ∂(ρ.toMeasure.comap Subtype.val)) = spectralTubeTransform ρ.toMeasure z
  rw [integral_subtype_comap isClosed_coordinateSpectralCone.measurableSet
      (fun q => Complex.exp (spectralTubeExponent z q)),
    Measure.restrict_eq_self_of_ae_mem hs]
  rfl

/-- One positive cone-supported measure gives the real and complex diagonal
translation coefficients of a given polynomial. Its mass is the squared OS norm. -/
theorem exists_tangentTranslationOperator_polynomial_eq_spectralTubeTransform
    (P : Word (coordinateFieldMirror j) →₀ ℂ) :
    ∃ ρ : FiniteMeasure (ℝ × P₂),
      ρ.toMeasure.support ⊆ coordinateSpectralCone ∧
      ρ.toMeasure.real univ = ‖(polynomial D P : Hilbert D)‖ ^ 2 ∧
      (∀ (t : ℝ≥0) (y : P₂),
        gram (kernel μ (coordinateFieldMirror j)) P
          (action (translationWord (coordinate_packetNormal j) (coordinatePacketTransverse j)
            (coordinatePacketTransverse_reflect j) t y) P) = packetEnergyFourier ρ t y) ∧
      ∀ z : Fin 3 → ℂ, 0 < coordinateTubeMargin 0 z →
        ⟪(polynomial D P : Hilbert D),
          tangentTranslationOperator ν p ha hw hm j z (polynomial D P : Hilbert D)⟫_ℂ =
        spectralTubeTransform ρ.toMeasure z := by
  obtain ⟨ρ, hcone, hρ⟩ := exists_coordinate_polynomial_translation_energy_measure_cone ν p ha hw hm j P
  refine ⟨ρ, hcone, ?_, hρ, fun _ hz =>
    inner_tangentTranslationOperator_polynomial_eq_spectralTubeTransform ν p ha hw hm j P ρ hcone hρ hz⟩
  have hzero := congrArg Complex.re (hρ 0 0)
  rw [action_translationWord_zero, ← inner_polynomial D] at hzero
  have hnorm : (⟪polynomial D P, polynomial D P⟫_ℂ).re = ‖polynomial D P‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [hnorm] at hzero
  simpa [packetEnergyFourier, packetEnergyFourierKernel, measureReal_def] using hzero.symm

private theorem inner_map_packetPolarization {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →ₗ[ℂ] H) (u v : H) :
    let w : Fin 4 → H := ![u + v, u - v, u + Complex.I • v, u - Complex.I • v]
    ⟪u, A v⟫_ℂ = ∑ k, packetPolarizationCoeff k * ⟪w k, A (w k)⟫_ℂ := by
  have h := congrArg (starRingEnd ℂ) (inner_map_polarization A u v)
  simp only [map_div₀, map_sub, map_add, map_mul, map_ofNat, Complex.conj_I,
    inner_conj_symm] at h
  rw [h]
  simp only [Fin.sum_univ_succ, packetPolarizationCoeff, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, map_add, map_sub]
  ring

private theorem sum_packetPolarization_mass {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u v : H) :
    let w : Fin 4 → H := ![u + v, u - v, u + Complex.I • v, u - Complex.I • v]
    ∑ k, ‖packetPolarizationCoeff k‖ * ‖w k‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  dsimp only
  have h₁ := parallelogram_law_with_norm ℂ u v
  have h₂ := parallelogram_law_with_norm ℂ u (Complex.I • v)
  rw [norm_smul, Complex.norm_I, one_mul] at h₂
  norm_num [Fin.sum_univ_succ, packetPolarizationCoeff, norm_div]
  linarith

/-- Four diagonal cone measures recover a mixed matrix element throughout the complex
translation tube. Their coefficient-weighted masses sum to the two squared OS norms. -/
theorem exists_tangentTranslationOperator_mixed_spectralTubeTransform
    (P R : Word (coordinateFieldMirror j) →₀ ℂ) :
    let w : Fin 4 → (Word (coordinateFieldMirror j) →₀ ℂ) :=
      ![P + R, P - R, P + Complex.I • R, P - Complex.I • R]
    ∃ ρ : Fin 4 → FiniteMeasure (ℝ × P₂),
      (∀ k, (ρ k).toMeasure.support ⊆ coordinateSpectralCone) ∧
      (∀ k, (ρ k).toMeasure.real univ = ‖(polynomial D (w k) : Hilbert D)‖ ^ 2) ∧
      (∑ k, ‖packetPolarizationCoeff k‖ * (ρ k).toMeasure.real univ) =
        ‖(polynomial D P : Hilbert D)‖ ^ 2 + ‖(polynomial D R : Hilbert D)‖ ^ 2 ∧
      ∀ z : Fin 3 → ℂ, 0 < coordinateTubeMargin 0 z →
        ⟪(polynomial D P : Hilbert D), tangentTranslationOperator ν p ha hw hm j z (polynomial D R : Hilbert D)⟫_ℂ =
          ∑ k, packetPolarizationCoeff k * spectralTubeTransform (ρ k).toMeasure z := by
  let w : Fin 4 → (Word (coordinateFieldMirror j) →₀ ℂ) :=
      ![P + R, P - R, P + Complex.I • R, P - Complex.I • R]
  let u : Hilbert D := polynomial D P
  let v : Hilbert D := polynomial D R
  let wH : Fin 4 → Hilbert D := ![u + v, u - v, u + Complex.I • v, u - Complex.I • v]
  have hwH (k : Fin 4) : (polynomial D (w k) : Hilbert D) = wH k := by
    fin_cases k <;> simp [w, wH, u, v, UniformSpace.Completion.coe_add,
      UniformSpace.Completion.coe_sub, UniformSpace.Completion.coe_smul]
  choose ρ hcone hmass hreal htrans using fun k =>
    exists_tangentTranslationOperator_polynomial_eq_spectralTubeTransform ν p ha hw hm j (w k)
  refine ⟨ρ, hcone, hmass, ?_, ?_⟩
  · simpa only [hmass, hwH] using (sum_packetPolarization_mass u v)
  · intro z hz
    simp_rw [← htrans _ z hz, hwH]
    exact inner_map_packetPolarization (tangentTranslationOperator ν p ha hw hm j z).toLinearMap u v

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
