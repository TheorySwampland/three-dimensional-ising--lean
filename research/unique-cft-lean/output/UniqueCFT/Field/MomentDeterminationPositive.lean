module

public import UniqueCFT.Field.MomentDetermination
import IsingI.Moments
import NonzeroQFT.InsertionOSEndpointEnvelope
import NonzeroQFT.OddMoment
import NonzeroQFT.OSTensorPower
import NonzeroQFT.OSCutoffProduct
import NonzeroQFT.Magnetization
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions

/-! Determination by nonnegative compact tests. Spin flip eliminates odd
moments. A nonnegative majorant permits polarization along a single line
in test space, recovering the moments of an arbitrary signed compact test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (exists_realTensor cutoffJointMoment_eq_zero_of_odd cutoffJointMoment_eq_mixedMoment
   isMagnetizationAtMesh)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS (exists_compact_envelope)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

/-- Odd mixed moments vanish at every positive spacing by spin reversal. -/
theorem normalized_mixedMoment_eq_zero_of_odd (ν : CriticalState) (p : NormalizationTest)
    {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : Odd n) (f : Fin n → RealTest) :
    mixedMoment (normalizedFieldLaw ν p t) f = 0 := by
  obtain ⟨F, hF⟩ := exists_realTensor n f
  have he := cutoffJointMoment_eq_zero_of_odd ν (IsingI.asProbe p) t hn F
  rw [cutoffJointMoment_eq_mixedMoment ν (IsingI.asProbe p) (isMagnetizationAtMesh ht) f F hF] at he
  exact Complex.ofReal_eq_zero.mp he

/-- Spin reversal also eliminates every odd joint moment of a weak limit. -/
theorem mixedMoment_eq_zero_of_odd (hμ : IsSubsequentialScalingLimit ν p a μ)
    {n : ℕ} (hn : Odd n) (f : Fin n → RealTest) : mixedMoment μ f = 0 := by
  have ht := ((IsingI.mixed_moments_converge ν p a μ hμ).1 n f).2.2
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun j =>
    (normalized_mixedMoment_eq_zero_of_odd ν p (hμ.1.1 j) hn f).symm)

/-- A mixed power is one product over a concatenated family of tests. -/
theorem integrable_test_pow_mul_pow (hμ : IsSubsequentialScalingLimit ν p a μ)
    (f g : RealTest) (k l : ℕ) :
    Integrable (fun ω : TemperedField => (ω f) ^ k * (ω g) ^ l) μ.toMeasure := by
  let F := Fin.append (fun _ : Fin k => f) (fun _ : Fin l => g)
  have he (ω : TemperedField) : (∏ i, ω (F i)) = (ω f) ^ k * (ω g) ^ l := by
    rw [Fin.prod_univ_add]
    simp [F]
  simpa only [he] using ((IsingI.mixed_moments_converge ν p a μ hμ).1 (k + l) F).1

/-- The order-n moment of a family of tests on an affine line is a polynomial. -/
theorem analyticOnNhd_test_moment_line (hμ : IsSubsequentialScalingLimit ν p a μ)
    (f g : RealTest) (n : ℕ) :
    AnalyticOnNhd ℝ (fun t : ℝ => ∫ ω : TemperedField, (ω (t • g + f)) ^ n ∂μ.toMeasure)
      Set.univ := by
  let A (k : ℕ) (ω : TemperedField) := (ω g) ^ k * (ω f) ^ (n - k) * (n.choose k : ℝ)
  have hi (k : ℕ) : Integrable (A k) μ.toMeasure :=
    (integrable_test_pow_mul_pow hμ g f k (n - k)).mul_const _
  have hline (t : ℝ) : (∫ ω : TemperedField, (ω (t • g + f)) ^ n ∂μ.toMeasure) =
      ∑ k ∈ Finset.range (n + 1), t ^ k * ∫ ω, A k ω ∂μ.toMeasure := by
    have he (ω : TemperedField) : (ω (t • g + f)) ^ n =
        ∑ k ∈ Finset.range (n + 1), t ^ k * A k ω := by
      rw [map_add, map_smul, smul_eq_mul, add_pow]
      exact Finset.sum_congr rfl fun k _ => by simp only [A, mul_pow, mul_assoc]
    simp_rw [he]
    rw [integral_finsetSum _ fun k _ => (hi k).const_mul _]
    simp only [integral_const_mul]
  simp_rw [hline]
  exact Finset.analyticOnNhd_fun_sum _ fun k _ => (analyticOnNhd_id.pow k).mul analyticOnNhd_const

variable {q : NormalizationTest} {b : ℕ → ℝ} {η : FieldLaw}

/-- One positive ray per signed test suffices to compare any fixed moment. -/
theorem moment_eq_of_nonneg_compact
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hη : IsSubsequentialScalingLimit ν q b η)
    (n : ℕ) (h : ∀ g : RealTest, HasCompactSupport (⇑g) → (∀ x, 0 ≤ g x) →
      (∫ ω : TemperedField, (ω g) ^ n ∂μ.toMeasure) = ∫ ω : TemperedField, (ω g) ^ n ∂η.toMeasure)
    (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    (∫ ω : TemperedField, (ω f) ^ n ∂μ.toMeasure) = ∫ ω : TemperedField, (ω f) ^ n ∂η.toMeasure := by
  obtain ⟨g, hg, _, hdom⟩ := exists_compact_envelope f hf isOpen_univ (Set.subset_univ _)
  have he := (analyticOnNhd_test_moment_line hμ f g n).eq_of_eventuallyEq
    (analyticOnNhd_test_moment_line hη f g n) (z₀ := 2) (by
      filter_upwards [lt_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with t ht
      apply h (t • g + f)
      · exact (hg.smul_left (f := fun _ => t)).add hf
      · intro x
        change 0 ≤ t * g x + f x
        have hgt : 1 ≤ t := le_of_lt ht
        have hg0 := (abs_nonneg (f x)).trans (hdom x)
        have hle := le_mul_of_one_le_left hg0 hgt
        exact neg_le_iff_add_nonneg.mp ((neg_le_abs (f x)).trans ((hdom x).trans hle)))
  simpa only [zero_smul, zero_add] using congrFun he 0

/-- Even moments of nonnegative compact tests alone determine the law. -/
theorem law_eq_of_nonneg_compact_even_moments
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hη : IsSubsequentialScalingLimit ν q b η)
    (h : ∀ f : RealTest, HasCompactSupport (⇑f) → (∀ x, 0 ≤ f x) → ∀ n : ℕ,
      (∫ ω : TemperedField, (ω f) ^ (2 * n) ∂μ.toMeasure) =
        ∫ ω : TemperedField, (ω f) ^ (2 * n) ∂η.toMeasure) :
    μ = η := by
  apply law_eq_of_compact_moments hμ hη
  intro f hf n
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | hn
  · rw [hk, ← two_mul]
    exact moment_eq_of_nonneg_compact hμ hη _ (fun g hg hg0 => h g hg hg0 k) f hf
  · have he := (mixedMoment_eq_zero_of_odd hμ hn (fun _ => f)).trans
      (mixedMoment_eq_zero_of_odd hη hn (fun _ => f)).symm
    simpa only [mixedMoment, Fin.prod_const] using he

end UniqueCFT
end
