module

public import NonzeroQFT.InsertionOSSpace
public import NonzeroQFT.TranslationWord
public import NonzeroQFT.SpectralPacketUndelay

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Joint energy and momentum laws for actual finite reflected polynomials. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open Filter MeasureTheory OsterwalderSchraderAxiom
open scoped InnerProductSpace NNReal

local notation "P₂" => EuclideanSpace ℝ (Fin 2)

variable {μ : FieldLaw} {m : FieldMirror}

/-- Enumerate the monomials with nonzero coefficients in a finite polynomial. -/
def polynomialSupportWord (P : Word m →₀ ℂ) (i : Fin (Fintype.card ↥P.support)) : Word m :=
  ((Fintype.equivFin ↥P.support).symm i).val

/-- The coefficient of an enumerated monomial. -/
def polynomialSupportCoeff (P : Word m →₀ ℂ) (i : Fin (Fintype.card ↥P.support)) : ℂ :=
  P (polynomialSupportWord P i)

/-- The test probes in an enumerated monomial. -/
def polynomialSupportTest (P : Word m →₀ ℂ) (i : Fin (Fintype.card ↥P.support))
    (j : Fin (polynomialSupportWord P i).length) : RealTest :=
  ((polynomialSupportWord P i).get j).val

theorem polynomialSupportTest_compact (P : Word m →₀ ℂ) (i : Fin (Fintype.card ↥P.support))
    (j : Fin (polynomialSupportWord P i).length) :
    HasCompactSupport (polynomialSupportTest P i j : Point 2 → ℝ) :=
  ((polynomialSupportWord P i).get j).property.1

theorem polynomialSupportTest_halfSpace (P : Word m →₀ ℂ) (i : Fin (Fintype.card ↥P.support))
    (j : Fin (polynomialSupportWord P i).length) (x : Point 2) (hx : m.level x ≤ 0) :
    polynomialSupportTest P i j x = 0 :=
  ((polynomialSupportWord P i).get j).property.2 x hx

private theorem gram_eq_sum_rightAction {ι : Type*} (K : ι → ι → ℂ) (j : ι → ι)
    (P Q : ι →₀ ℂ) :
    gram K P (action j Q) = P.sum (fun a c => Q.sum fun b d => star c * d * K a (j b)) := by
  classical
  rw [gram_eq_sum]
  simp only [action, Finsupp.lmapDomain_apply]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun a _ => ?_
  change (Q.mapDomain j).sum (fun b d => star (P a) * d * K a b) = _
  exact Finsupp.sum_mapDomain_index (fun b => by simp) (fun b d e => by simp [mul_add, add_mul])

/-- The translated polynomial Gram coefficient is the joint packet pairing of its
enumerated terms. -/
theorem gram_polynomial_translation_eq_pair
    (hI : ∀ (l : ℕ) (g : Fin l → RealTest), Integrable
      (fun ω : TemperedField => ∏ i, ω (g i)) μ.toMeasure)
    {v : Point 2} (hv : PacketNormal m v) (transverse : P₂ →L[ℝ] Point 2)
    (hy : ∀ y, m.reflect (transverse y) = transverse y)
    (P : Word m →₀ ℂ) (t : ℝ≥0) (y : P₂) :
    gram (kernel μ m) P (action (translationWord hv transverse hy t y) P) =
      mirrorPolynomialPair μ (polynomialSupportCoeff P)
        (fun i l => shiftProbe ((t : ℝ) • v + transverse y) (polynomialSupportTest P i l))
        (fun i l => m.reflectTest (polynomialSupportTest P i l)) := by
  classical
  rw [gram_eq_sum_rightAction, mirrorPolynomialPair_eq_sum μ hI]
  simp only [polynomialSupportCoeff, polynomialSupportTest,
    ← kernel_translationWord_right hv transverse hy]
  let term (u w : Word m) := star (P u) * P w * kernel μ m u (translationWord hv transverse hy t y w)
  change (∑ u ∈ P.support, ∑ w ∈ P.support, term u w) =
    ∑ i, ∑ l, term (polynomialSupportWord P i) (polynomialSupportWord P l)
  let e := (Fintype.equivFin ↥P.support).symm
  change _ = ∑ i, ∑ l, term (e i).val (e l).val
  have he : (∑ i, ∑ l, term (e i).val (e l).val) = ∑ u : P.support, ∑ w : P.support, term u.val w.val := by
    calc
      _ = ∑ i, ∑ w : P.support, term (e i).val w.val :=
        Finset.sum_congr rfl fun i _ => e.sum_comp (fun w : P.support => term (e i).val w.val)
      _ = _ := e.sum_comp (fun u : P.support => ∑ w : P.support, term u.val w.val)
  rw [he, Finset.sum_coe_sort P.support (fun u => ∑ w : P.support, term u w)]
  exact Finset.sum_congr rfl fun u _ => (Finset.sum_coe_sort P.support (term u)).symm

/-- Every actual finite reflected polynomial has a joint energy and momentum law
for its forward translation coefficient. -/
theorem exists_polynomial_translation_energy_measure (ν : CriticalState) (p : NormalizationProbe)
    {a : ℕ → ℝ} (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a)
    (hm : ProbeMomentsConverge ν p a μ) (m : FieldMirror) {v : Point 2} (hv : PacketNormal m v)
    (transverse : P₂ →L[ℝ] Point 2) (hy : ∀ y, m.reflect (transverse y) = transverse y)
    (P : Word m →₀ ℂ) :
    ∃ ρ : FiniteMeasure (ℝ × P₂), (∀ᵐ q ∂ρ.toMeasure, 0 ≤ q.1) ∧
      ∀ (t : ℝ≥0) (y : P₂),
        gram (kernel μ m) P (action (translationWord hv transverse hy t y) P) =
          packetEnergyFourier ρ t y := by
  obtain ⟨ρ, hρ, h⟩ := exists_halfSpace_joint_packet_measure ν p ha hw hm m hv transverse hy
    (polynomialSupportCoeff P) (polynomialSupportTest P) (polynomialSupportTest_halfSpace P)
  refine ⟨ρ, hρ, fun t y => ?_⟩
  rw [gram_polynomial_translation_eq_pair (fun l f => (hm l f).1) hv transverse hy P t y]
  exact (h t t.property y).symm

/-- A delay in the identity-label packet representation preserves the joint spectral
support of the untranslated finite polynomial. -/
theorem exists_polynomial_translation_energy_measure_same_support
    (ν : CriticalState) (p : NormalizationProbe)
    {a : ℕ → ℝ} (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a)
    (hm : ProbeMomentsConverge ν p a μ) (m : FieldMirror) {v : Point 2} (hv : PacketNormal m v)
    (r : CubicLabel) (hr : ∀ x : Point 2, r.pointEquiv x = m.reflect x)
    (transverse : P₂ →L[ℝ] Point 2) (hy : ∀ y, m.reflect (transverse y) = transverse y)
    (P : Word m →₀ ℂ) :
    ∃ ρ : FiniteMeasure (ℝ × P₂), (∀ᵐ q ∂ρ.toMeasure, 0 ≤ q.1) ∧
      (∀ (t : ℝ≥0) (y : P₂),
        gram (kernel μ m) P (action (translationWord hv transverse hy t y) P) =
          packetEnergyFourier ρ t y) ∧
      ∀ (A : ℝ), 0 ≤ A → ∀ τ : FiniteMeasure (ℝ × P₂),
        (∀ᵐ q ∂τ.toMeasure, 0 ≤ q.1) →
        (∀ t, 0 ≤ t → ∀ y, packetEnergyFourier τ t y =
          packetMatrixQuadratic (fun u z g h => spectralPacketCorrelation μ (polynomialSupportCoeff P)
            (CubicLabel.orbitFamily (polynomialSupportTest P))
            ((A + u) • v + transverse z) (r.orbitLabelEquiv g) h)
            (Pi.single CubicLabel.identity 1) t y) →
        ρ.toMeasure.support = τ.toMeasure.support := by
  obtain ⟨ρ, hρ, h, hs⟩ := exists_halfSpace_packet_same_support ν p ha hw hm m hv r hr transverse hy
    (polynomialSupportCoeff P) (polynomialSupportTest P) (polynomialSupportTest_halfSpace P)
  refine ⟨ρ, hρ, fun t y => ?_, hs⟩
  rw [gram_polynomial_translation_eq_pair (fun l f => (hm l f).1) hv transverse hy P t y]
  exact (h t t.property y).symm

private theorem packetEnergyFourier_re_zeroMomentum_le
    (ρ : FiniteMeasure (ℝ × P₂))
    (hρ : ∀ᵐ q ∂ρ.toMeasure, 0 ≤ q.1) {t : ℝ} (ht : 0 ≤ t) :
    (packetEnergyFourier ρ t 0).re ≤ (packetEnergyFourier ρ 0 0).re := by
  have hk (s : ℝ) (q : ℝ × P₂) :
      packetEnergyFourierKernel s 0 q = (Real.exp (-(s * q.1)) : ℂ) := by
    rw [Complex.ofReal_exp]
    simp [packetEnergyFourierKernel]
  have hb : ∀ᵐ q ∂ρ.toMeasure, Real.exp (-(t * q.1)) ≤ 1 :=
    hρ.mono fun q hq => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht hq))
  have hi : Integrable (fun q : ℝ × P₂ => Real.exp (-(t * q.1))) ρ.toMeasure := by
    apply Integrable.of_bound (by fun_prop) 1
    exact hb.mono fun q hq => by
      rwa [Real.norm_of_nonneg (Real.exp_pos _).le]
  simp only [packetEnergyFourier, hk, integral_complex_ofReal, Complex.ofReal_re,
    zero_mul, neg_zero, Real.exp_zero]
  exact integral_mono_ae hi (integrable_const 1) hb

/-- The real forward translations of a finite polynomial contract its reflected OS norm. -/
theorem norm_polynomial_translation_le (ν : CriticalState) (p : NormalizationProbe)
    {a : ℕ → ℝ} (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a)
    (hm : ProbeMomentsConverge ν p a μ) (m : FieldMirror) {v : Point 2} (hv : PacketNormal m v)
    (transverse : P₂ →L[ℝ] Point 2) (hy : ∀ y, m.reflect (transverse y) = transverse y)
    (D : Datum μ m) (t : ℝ≥0) (y : P₂) (P : Word m →₀ ℂ) :
    ‖polynomial D (action (translationWord hv transverse hy t y) P)‖ ≤ ‖polynomial D P‖ := by
  obtain ⟨ρ, hρ, hP⟩ := exists_polynomial_translation_energy_measure ν p ha hw hm m hv transverse hy P
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    inner_polynomial, inner_polynomial, gram_translationWord D.stationary hv transverse hy,
    sub_self, hP (t + t) 0]
  have hzero := hP 0 0
  rw [action_translationWord_zero] at hzero
  rw [hzero]
  exact packetEnergyFourier_re_zeroMomentum_le ρ hρ (t + t).property

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
end
