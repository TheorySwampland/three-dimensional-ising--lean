module

public import UniqueCFT.Field.Characteristic
public import UniqueCFT.Field.MomentDeterminationBound
import NonzeroQFT.InsertionWick
import NonzeroQFT.InsertionOSEndpointEnvelope
import IsingI.Moments

/-! Moment determinacy for weak limits of the Ising magnetization.
Compact test functions have a smooth positive majorant, so the lattice Wick
bound passes to the limit with a fixed Gaussian parameter at every order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ProbeMomentsConverge)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS (exists_compact_envelope)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

/-- Every power of a smeared field is integrable under a subsequential limit. -/
theorem integrable_test_pow (hμ : IsSubsequentialScalingLimit ν p a μ)
    (f : RealTest) (n : ℕ) :
    Integrable (fun ω : TemperedField => (ω f) ^ n) μ.toMeasure := by
  simpa only [Fin.prod_const] using
    ((IsingI.mixed_moments_converge ν p a μ hμ).1 n (fun _ => f)).1

/-- Labelled Wick domination passes to a moment-convergent sequence.
A constant positive mesh is allowed, giving the finite-mesh estimate as well. -/
theorem wick_moment_bound_of_convergence (hmμ : MixedMomentsConverge ν p a μ)
    (ha : ∀ j, 0 < a j)
    {f g : RealTest} (hgc : HasCompactSupport (⇑g)) (hg : ∀ x, |f x| ≤ g x) :
    HasWickMomentBound μ.toMeasure (fun ω => ω f)
      (∫ ω : TemperedField, (ω g) ^ 2 ∂μ.toMeasure) := by
  have hm : ProbeMomentsConverge ν.val (IsingI.asProbe p) a μ := hmμ
  intro n
  have hb := hm.abs_integral_prod_le_wick (ν := ν) ha n
    (fun _ => f) (fun _ => g) (fun _ => hgc) (fun _ => hg)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Finset.sum_const, Fintype.card_perm, nsmul_eq_mul, ← sq, Nat.mul_comm n 2] at hb
  refine (le_abs_self _).trans (hb.trans_eq ?_)
  rw [div_eq_mul_inv]
  ring

/-- A compact envelope fixes one Gaussian moment bound for every order. -/
theorem wick_moment_bound (hμ : IsSubsequentialScalingLimit ν p a μ)
    {f g : RealTest} (hgc : HasCompactSupport (⇑g)) (hg : ∀ x, |f x| ≤ g x) :
    HasWickMomentBound μ.toMeasure (fun ω => ω f)
      (∫ ω : TemperedField, (ω g) ^ 2 ∂μ.toMeasure) :=
  wick_moment_bound_of_convergence (ν := ν)
    (IsingI.mixed_moments_converge ν p a μ hμ).1 hμ.1.1 hgc hg

/-- Absolute exponential moments of a compact smearing are finite. -/
theorem integrable_exp_abs_test (hμ : IsSubsequentialScalingLimit ν p a μ)
    {f : RealTest} (hf : HasCompactSupport (⇑f)) :
    Integrable (fun ω : TemperedField => Real.exp |ω f|) μ.toMeasure := by
  obtain ⟨g, hgc, _, hg⟩ := exists_compact_envelope f hf isOpen_univ (Set.subset_univ _)
  exact (wick_moment_bound hμ hgc hg).integrable_exp_abs
    (continuous_eval_const f).measurable (fun n => integrable_test_pow hμ f (2 * n))

/-- A compactly supported test has an absolutely convergent characteristic series. -/
theorem fieldCharacteristic_hasSum (hμ : IsSubsequentialScalingLimit ν p a μ)
    {f : RealTest} (hf : HasCompactSupport (⇑f)) :
    HasSum (fun n : ℕ => Complex.ofReal (∫ ω : TemperedField, (ω f) ^ n ∂μ.toMeasure) *
      Complex.I ^ n / (n.factorial : ℂ)) (fieldCharacteristic μ f) :=
  hasSum_characteristic_of_integrable_exp_abs (continuous_eval_const f).measurable
    (integrable_exp_abs_test hμ hf)

variable {q : NormalizationTest} {b : ℕ → ℝ} {η : FieldLaw}

/-- Equality of single-window moments on compact real tests suffices.
The meshes and the two normalizing probes need not coincide. -/
theorem law_eq_of_compact_moments
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hη : IsSubsequentialScalingLimit ν q b η)
    (h : ∀ f : RealTest, HasCompactSupport (⇑f) → ∀ n : ℕ,
      (∫ ω : TemperedField, (ω f) ^ n ∂μ.toMeasure) = ∫ ω : TemperedField, (ω f) ^ n ∂η.toMeasure) :
    μ = η := by
  apply field_law_ext_of_compact_characteristic
  intro f hf
  refine (fieldCharacteristic_hasSum hμ hf).unique ?_
  refine (fieldCharacteristic_hasSum hη hf).congr_fun ?_
  intro n
  rw [h f hf n]

/-- Single-test moments determine any two subsequential laws. -/
theorem law_eq_of_moments
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hη : IsSubsequentialScalingLimit ν q b η)
    (h : ∀ (f : RealTest) (n : ℕ),
      (∫ ω : TemperedField, (ω f) ^ n ∂μ.toMeasure) = ∫ ω : TemperedField, (ω f) ^ n ∂η.toMeasure) :
    μ = η :=
  law_eq_of_compact_moments hμ hη fun f _ => h f

end UniqueCFT
end
