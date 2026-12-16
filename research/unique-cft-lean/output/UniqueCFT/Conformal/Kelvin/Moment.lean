module

public import UniqueCFT.Conformal.Kelvin.Jacobian
public import UniqueCFT.Conformal.Magnetic.LawMoment
import NonzeroQFT.AngularVolume
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Inversion of repeated compact smearings of the magnetic field.
No disjointness is required of the supports. The lattice moment identity
eliminates possible diagonal terms before changing variables. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Kelvin

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open Set Filter MeasureTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ : ℝ} {K : CorrelationKernel} {n : ℕ}

def away (n : ℕ) : Set (Config 2 n) := {x | ∀ i, x i ≠ 0}

theorem measurable_away (n : ℕ) : MeasurableSet (away n) := by
  rw [away,ofPred_forall]
  exact (isOpen_iInter_of_finite fun i =>
    isOpen_ne_fun (continuous_apply i) continuous_const).measurableSet

theorem image_away (n : ℕ) : positions '' away n = away n := by
  have hm : MapsTo positions (away n) (away n) :=
    fun _ hx i => fun h => hx i (inv_eq_zero.mp h)
  exact Subset.antisymm (image_subset_iff.mpr hm)
    (fun x hx => ⟨positions x,hm hx,positions_twice x⟩)

private theorem restrict (f : Fin n → RealTest) (hf : ∀ i, Good (f i))
    (g : Config 2 n → ℝ) :
    (∫ x in away n, productWeight f x * g x) = ∫ x, productWeight f x * g x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  by_contra hn
  apply hx
  intro i
  exact (hf i).nonzero (subset_tsupport _ (Finset.prod_ne_zero_iff.mp
    (left_ne_zero_of_mul hn) i (Finset.mem_univ _)))

private theorem factor {x : Point 2} (hx : x ≠ 0) (Δ : ℝ) :
    radius x ^ (2*Δ-6) = (radius x ^ 2)⁻¹ ^ 3 * radius x ^ (2*Δ) := by
  rw [Real.rpow_sub (radius_pos_of_ne x hx),inv_pow,← pow_mul]
  norm_num [div_eq_mul_inv,mul_comm]

theorem product_weight (hc : IsConformallyCovariant Δ K)
    (f : Fin n → RealTest) (hf : ∀ i, Good (f i)) {x : Config 2 n}
    (hx : x ∈ away n) (hi : Function.Injective x) :
    productWeight (fun i => test Δ (f i) (hf i)) x * K n x =
      |(differential x).det| • (productWeight f (positions x) * K n (positions x)) := by
  have he : K n (positions x) = (∏ i, radius (x i) ^ (2*Δ)) * K n x := (hc n x hi).2 hx
  rw [he,abs_det_positions hx,smul_eq_mul]
  simp only [productWeight,test_apply,positions,Finset.prod_mul_distrib]
  have h : (∏ i, radius (x i) ^ (2*Δ-6)) =
      (∏ i, (radius (x i)^2)⁻¹ ^ 3) * ∏ i, radius (x i) ^ (2*Δ) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => factor (hx i) _
  rw [h]
  ring

theorem mixed (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    (f : Fin n → RealTest) (hf : ∀ i, Good (f i)) :
    mixedMoment μ (fun i => test Δ (f i) (hf i)) = mixedMoment μ f := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Config 2 n)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin n => (volume : Measure (Point 2)))
  obtain ⟨_,K,hK,hcov⟩ := hcf
  have hg (i) := test_good Δ (f i) (hf i)
  rw [Magnetic.mixedMoment_eq_kernel hμ hK _ (fun i => (hg i).1),
    Magnetic.mixedMoment_eq_kernel hμ hK f (fun i => (hf i).1),
    ← restrict _ hg (K n), ← restrict f hf (K n)]
  have hi : InjOn positions (away n) :=
    (show Function.Involutive (@positions n) from positions_twice).injective.injOn
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume (measurable_away n)
    (f' := differential) (fun _ hx => (hasFDerivAt_positions hx).hasFDerivWithinAt)
    hi (fun x => productWeight f x * K n x)
  rw [image_away] at he
  rw [he]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurable_away n),ae_restrict_of_ae (ae_injective_config n)]
    with x hx hi
  exact product_weight hcov f hf hx hi

end UniqueCFT.Kelvin
end
