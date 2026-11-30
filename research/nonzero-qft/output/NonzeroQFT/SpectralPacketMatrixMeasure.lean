module

public import NonzeroQFT.SpectralPacketScalar
public import NonzeroQFT.SpectralPacketUnique
public import Mathlib.MeasureTheory.Measure.Complex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Polarization of the joint scalar packet measures into a complex measure matrix. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Finset MeasureTheory
open scoped NNReal ComplexConjugate

/-- The coefficients of complex polarization, in phase order `1, -1, I, -I`. -/
def packetPolarizationCoeff : Fin 4 → ℂ := ![1 / 4, -1 / 4, -Complex.I / 4, Complex.I / 4]

/-- The complex measure with real part given by a finite positive measure and zero imaginary
part. -/
def packetComplexMeasure {X : Type*} [MeasurableSpace X] (ρ : FiniteMeasure X) :
    ComplexMeasure X := ρ.toMeasure.toSignedMeasure.toComplexMeasure 0

theorem packetComplexMeasure_apply {X : Type*} [MeasurableSpace X] (ρ : FiniteMeasure X)
    {s : Set X} (hs : MeasurableSet s) : packetComplexMeasure ρ s = (ρ.toMeasure.real s : ℂ) := by
  apply Complex.ext <;> simp [packetComplexMeasure, SignedMeasure.toComplexMeasure_apply,
    Measure.toSignedMeasure_apply_measurable hs]

/-- The complex measure given by the four positive parts of a polarization. -/
def packetPolarizedMeasure {X : Type*} [MeasurableSpace X] (ρ : Fin 4 → FiniteMeasure X) :
    ComplexMeasure X := ∑ i, packetPolarizationCoeff i • packetComplexMeasure (ρ i)

theorem packetPolarizedMeasure_apply {X : Type*} [MeasurableSpace X]
    (ρ : Fin 4 → FiniteMeasure X) {s : Set X} (hs : MeasurableSet s) :
    packetPolarizedMeasure ρ s = ∑ i, packetPolarizationCoeff i * ((ρ i).toMeasure.real s : ℂ) := by
  simp [packetPolarizedMeasure, packetComplexMeasure_apply _ hs, smul_eq_mul]

/-- Four vectors used to extract one entry from a sesquilinear quadratic form. -/
def packetPolarizationVector {G : Type*} [DecidableEq G] (g h : G) :
    Fin 4 → G → ℂ :=
  ![Pi.single g 1 + Pi.single h 1, Pi.single g 1 - Pi.single h 1,
    Pi.single g 1 + Complex.I • Pi.single h 1, Pi.single g 1 - Complex.I • Pi.single h 1]

/-- Polarization recovers an entry of an arbitrary finite complex matrix. -/
theorem matrixQuadratic_polarization {G : Type*} [Fintype G] [DecidableEq G]
    (M : G → G → ℂ) (g h : G) :
    let Q (b : G → ℂ) : ℂ := ∑ i, ∑ j, star (b i) * b j * M i j
    ∑ i, packetPolarizationCoeff i * Q (packetPolarizationVector g h i) = M g h := by
  let B (u v : G → ℂ) : ℂ := ∑ i, ∑ j, star (u i) * v j * M i j
  let e (i : G) : G → ℂ := Pi.single i 1
  have add_left (u v w : G → ℂ) : B (u + v) w = B u w + B v w := by
    simp only [B, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]
  have add_right (u v w : G → ℂ) : B u (v + w) = B u v + B u w := by
    simp only [B, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  have smul_left (a : ℂ) (u v : G → ℂ) : B (a • u) v = star a * B u v := by
    simp only [B, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have smul_right (a : ℂ) (u v : G → ℂ) : B u (a • v) = a * B u v := by
    simp only [B, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have entry (i j : G) : B (e i) (e j) = M i j := by
    unfold B
    rw [Fintype.sum_eq_single i]
    · rw [Fintype.sum_eq_single j]
      · simp [e]
      · intro k hk
        simp [e, Pi.single_eq_of_ne hk]
    · intro k hk
      simp [e, Pi.single_eq_of_ne hk]
  change ∑ i, packetPolarizationCoeff i * B (packetPolarizationVector g h i)
    (packetPolarizationVector g h i) = _
  have he (i : G) : (Pi.single i (1 : ℂ)) = e i := rfl
  simp [Fin.sum_univ_succ, packetPolarizationCoeff, packetPolarizationVector]
  simp only [he, sub_eq_add_neg, ← neg_one_smul ℂ (e h), ← neg_smul,
    add_left, add_right, smul_left, smul_right, entry, star_neg, star_one,
    Complex.star_def, Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The fixed four-part entry measures recover the entire matrix transform. -/
theorem packetMatrixMeasure_transform {G : Type*} [Fintype G] [DecidableEq G]
    {K : ℝ → EuclideanSpace ℝ (Fin 2) → G → G → ℂ}
    (ρ : (G → ℂ) → FiniteMeasure PacketPowerMomentum)
    (hρ : ∀ b t, 0 ≤ t → ∀ y, packetPowerFourier (ρ b) t y = packetMatrixQuadratic K b t y)
    (t : ℝ) (ht : 0 ≤ t) (y : EuclideanSpace ℝ (Fin 2)) (g h : G) :
    ∑ i, packetPolarizationCoeff i * packetPowerFourier (ρ (packetPolarizationVector g h i)) t y =
      K t y g h := by
  simp_rw [hρ _ t ht y]
  exact matrixQuadratic_polarization (K t y) g h

private def packetFiniteMix {ι : Type*} [Fintype ι] (c : ι → ℝ≥0)
    (μ : ι → FiniteMeasure PacketPowerMomentum) : FiniteMeasure PacketPowerMomentum :=
  ⟨∑ i, c i • (μ i).toMeasure, inferInstance⟩

private theorem packetPowerFourier_finiteMix {ι : Type*} [Fintype ι] (c : ι → ℝ≥0)
    (μ : ι → FiniteMeasure PacketPowerMomentum)
    (t : ℝ) (ht : 0 ≤ t) (y : EuclideanSpace ℝ (Fin 2)) :
    packetPowerFourier (packetFiniteMix c μ) t y =
      ∑ i, ((c i : ℝ) : ℂ) * packetPowerFourier (μ i) t y := by
  let f (z : PacketPowerMomentum) :=
    (((z.1 : ℝ) ^ t : ℝ) : ℂ) * Complex.exp (Complex.I * (inner ℝ z.2 y : ℝ))
  have hcont : Continuous f :=
    (Complex.continuous_ofReal.comp ((Real.continuous_rpow_const ht).comp
      (continuous_subtypeVal.comp continuous_fst))).mul (by fun_prop)
  have hf (i : ι) : Integrable f (c i • (μ i).toMeasure) := by
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
    dsimp only [f]
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg z.1.property.1 t)]
    exact Real.rpow_le_one z.1.property.1 z.1.property.2 ht
  change (∫ z, f z ∂(∑ i, c i • (μ i).toMeasure)) = _
  rw [integral_finsetSum_measure (fun i _ => hf i)]
  simp only [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  rfl

private theorem packetFiniteMix_real {ι : Type*} [Fintype ι] (c : ι → ℝ≥0)
    (μ : ι → FiniteMeasure PacketPowerMomentum) (s : Set PacketPowerMomentum) :
    (packetFiniteMix c μ).toMeasure.real s = ∑ i, (c i : ℝ) * (μ i).toMeasure.real s := by
  change (∑ i, c i • (μ i).toMeasure).real s = _
  simp only [measureReal_def, ← Measure.sum_fintype, Measure.sum_apply_of_countable, tsum_fintype]
  rw [ENNReal.toReal_sum]
  · simp
  · intro i hi
    exact measure_ne_top _ _

private theorem packetPowerFourier_real_sum_zero {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (μ : ι → FiniteMeasure PacketPowerMomentum)
    (h : ∀ t, 0 ≤ t → ∀ y, ∑ i, (a i : ℂ) * packetPowerFourier (μ i) t y = 0)
    (s : Set PacketPowerMomentum) : ∑ i, a i * (μ i).toMeasure.real s = 0 := by
  let pos (i : ι) := (a i).toNNReal
  let neg (i : ι) := (-a i).toNNReal
  have hdiff (i : ι) : (pos i : ℝ) - (neg i : ℝ) = a i := by
    simp only [pos, neg, Real.coe_toNNReal']
    cases le_total 0 (a i) <;> grind
  have hdiffC (i : ι) : ((pos i : ℝ) : ℂ) - ((neg i : ℝ) : ℂ) = (a i : ℂ) := by
    exact_mod_cast hdiff i
  have heq : packetFiniteMix pos μ = packetFiniteMix neg μ := by
    apply packetPowerFourier_injective
    intro t ht y
    rw [packetPowerFourier_finiteMix _ _ _ ht, packetPowerFourier_finiteMix _ _ _ ht,
        ← sub_eq_zero, ← Finset.sum_sub_distrib]
    simpa only [← sub_mul, hdiffC] using h t ht y
  have hvalues := congrArg (fun ν : FiniteMeasure PacketPowerMomentum => ν.toMeasure.real s) heq
  simp only [packetFiniteMix_real] at hvalues
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hvalues
  simpa only [← sub_mul, hdiff] using hvalues

private theorem packetPowerFourier_neg (μ : FiniteMeasure PacketPowerMomentum)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    packetPowerFourier μ t (-y) = conj (packetPowerFourier μ t y) := by
  rw [packetPowerFourier, packetPowerFourier, ← integral_conj]
  simp only [inner_neg_right, Complex.ofReal_neg, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj, Complex.conj_I, mul_neg, neg_mul]

private theorem packetPowerFourier_parts_vanish {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (μ : ι → FiniteMeasure PacketPowerMomentum)
    (h : ∀ t, 0 ≤ t → ∀ y, ∑ i, c i * packetPowerFourier (μ i) t y = 0) :
    (∀ t, 0 ≤ t → ∀ y, ∑ i, ((c i).re : ℂ) * packetPowerFourier (μ i) t y = 0) ∧
    (∀ t, 0 ≤ t → ∀ y, ∑ i, ((c i).im : ℂ) * packetPowerFourier (μ i) t y = 0) := by
  have hc (t : ℝ) (ht : 0 ≤ t) (y : EuclideanSpace ℝ (Fin 2)) :
      ∑ i, conj (c i) * packetPowerFourier (μ i) t y = 0 := by
    simpa only [map_sum, map_mul, packetPowerFourier_neg, Complex.conj_conj, map_zero]
      using congrArg (fun z : ℂ => conj z) (h t ht (-y))
  have hre (z : ℂ) : (z.re : ℂ) = (z + conj z) / 2 :=
    RCLike.re_eq_add_conj z
  have him (z : ℂ) : (z.im : ℂ) = Complex.I * (conj z - z) / 2 :=
    RCLike.im_eq_conj_sub z
  constructor
  · intro t ht y
    simp_rw [hre, div_mul_eq_mul_div, add_mul, ← Finset.sum_div,
      Finset.sum_add_distrib, h t ht y, hc t ht y, add_zero, zero_div]
  · intro t ht y
    simp_rw [him, div_mul_eq_mul_div, mul_assoc, sub_mul, ← Finset.sum_div,
      ← Finset.mul_sum, Finset.sum_sub_distrib, hc t ht y, h t ht y, sub_zero, mul_zero, zero_div]

/-- A complex linear identity for packet transforms holds on every set of the joint spectrum. -/
theorem packetPowerFourier_sum_zero_real {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (μ : ι → FiniteMeasure PacketPowerMomentum)
    (h : ∀ t, 0 ≤ t → ∀ y, ∑ i, c i * packetPowerFourier (μ i) t y = 0)
    (s : Set PacketPowerMomentum) : ∑ i, c i * ((μ i).toMeasure.real s : ℂ) = 0 := by
  obtain ⟨hre, him⟩ := packetPowerFourier_parts_vanish c μ h
  apply Complex.ext
  · simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.zero_re] using
      packetPowerFourier_real_sum_zero (fun i => (c i).re) μ hre s
  · simpa only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add, Complex.zero_im] using
      packetPowerFourier_real_sum_zero (fun i => (c i).im) μ him s

/-- The polarization measures assemble setwise into the positive measure of each vector. -/
theorem packetMatrixMeasure_coherent {G : Type*} [Fintype G] [DecidableEq G]
    {K : ℝ → EuclideanSpace ℝ (Fin 2) → G → G → ℂ}
    (ρ : (G → ℂ) → FiniteMeasure PacketPowerMomentum)
    (hρ : ∀ b t, 0 ≤ t → ∀ y, packetPowerFourier (ρ b) t y = packetMatrixQuadratic K b t y)
    (b : G → ℂ) {s : Set PacketPowerMomentum} (hs : MeasurableSet s) :
    (∑ g, ∑ h, star (b g) * b h *
        packetPolarizedMeasure (fun i => ρ (packetPolarizationVector g h i)) s) =
      ((ρ b).toMeasure.real s : ℂ) := by
  let σ : Option (G × G × Fin 4) → FiniteMeasure PacketPowerMomentum
    | none => ρ b
    | some (g, h, i) => ρ (packetPolarizationVector g h i)
  let c : Option (G × G × Fin 4) → ℂ
    | none => -1
    | some (g, h, i) => star (b g) * b h * packetPolarizationCoeff i
  have hzero : ∀ t, 0 ≤ t → ∀ y, ∑ i, c i * packetPowerFourier (σ i) t y = 0 := by
    intro t ht y
    simp only [Fintype.sum_option, Fintype.sum_prod_type, c, σ, neg_one_mul]
    rw [neg_add_eq_zero, hρ b t ht y]
    simp only [packetMatrixQuadratic]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [packetMatrixMeasure_transform ρ hρ t ht y]
  have h := packetPowerFourier_sum_zero_real c σ hzero s
  simp only [Fintype.sum_option, Fintype.sum_prod_type, c, σ, neg_one_mul] at h
  simpa only [packetPolarizedMeasure_apply _ hs, Finset.mul_sum, mul_assoc] using
    (neg_add_eq_zero.mp h).symm

/-- A positive joint law for every quadratic form of the kernel gives one coherent matrix of
complex measures. The four positive parts of each entry represent the kernel at every time
and transverse shift, and each vector recovers its positive law on every Borel set. -/
theorem exists_packetMatrixMeasure {G : Type*} [Fintype G]
    {K : ℝ → EuclideanSpace ℝ (Fin 2) → G → G → ℂ}
    (hK : ∀ b : G → ℂ, ∃ ρ : FiniteMeasure PacketPowerMomentum,
      ∀ t, 0 ≤ t → ∀ y, packetPowerFourier ρ t y = packetMatrixQuadratic K b t y) :
    ∃ parts : G → G → Fin 4 → FiniteMeasure PacketPowerMomentum,
      (∀ t, 0 ≤ t → ∀ y g h,
        ∑ i, packetPolarizationCoeff i * packetPowerFourier (parts g h i) t y = K t y g h) ∧
      ∀ b : G → ℂ, ∃ ρ : FiniteMeasure PacketPowerMomentum,
        (∀ t, 0 ≤ t → ∀ y, packetPowerFourier ρ t y = packetMatrixQuadratic K b t y) ∧
        ∀ s, MeasurableSet s →
          (∑ g, ∑ h, star (b g) * b h * packetPolarizedMeasure (parts g h) s) =
            (ρ.toMeasure.real s : ℂ) := by
  classical
  choose ρ hρ using hK
  exact ⟨fun g h i => ρ (packetPolarizationVector g h i),
    packetMatrixMeasure_transform ρ hρ,
    fun b => ⟨ρ b, hρ b, fun _ hs => packetMatrixMeasure_coherent ρ hρ b hs⟩⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
