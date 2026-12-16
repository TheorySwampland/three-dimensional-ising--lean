module

public import UniqueCFT.Conformal.DistributionDivergence
import UniqueCFT.Conformal.Flow

/-! Transpose the special conformal variation from tests to a smooth
kernel, locally on the separated locus. The compact factor insulates
all derivatives from arbitrary kernel values at collisions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation MeasureTheory Filter
open scoped ContDiff Topology

variable {n : ℕ} {S F : Config 2 n → ℝ}

/-- The time-axis Ward differential operator acting on a single n-point function. -/
def timeWardOperator (Δ : ℝ) (S : Config 2 n → ℝ) (x : Config 2 n) : ℝ :=
  fderiv ℝ S x (timeWardVelocity x) + (2 * Δ * ∑ i, x i 0) * S x

/-- The pointwise Ward expression is continuous at each separated configuration. -/
theorem continuousAt_timeWardOperator (hs : ContDiffOn ℝ 1 S {x | Function.Injective x})
    (Δ : ℝ) {x : Config 2 n} (hx : Function.Injective x) :
    ContinuousAt (timeWardOperator Δ S) x := by
  have h := hs.contDiffAt ((isOpen_distinct_config n).mem_nhds hx)
  have hd : ContinuousAt (fderiv ℝ S) x := (h.fderiv_right (m := 0) (by simp)).continuousAt
  have hm : Continuous (fun y : Config 2 n => ∑ i, y i 0) :=
    continuous_finsetSum _ fun i _ => (contDiff_apply_apply ℝ (n := 1) i 0).continuous
  exact (hd.clm_apply contDiff_timeWardVelocity.continuous.continuousAt).add
    ((continuousAt_const.mul hm.continuousAt).mul h.continuousAt)

private theorem contDiff_local_product (hs : ContDiffOn ℝ 1 S {x | Function.Injective x})
    (hf : ContDiff ℝ 1 F) (ht : ∀ x ∈ tsupport F, Function.Injective x) :
    ContDiff ℝ 1 (S * F) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport F
  · exact (hs.contDiffAt ((isOpen_distinct_config n).mem_nhds (ht x hx))).mul hf.contDiffAt
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp only [Pi.mul_apply, hy, Pi.zero_apply, mul_zero]

/-- A compact test supported off collisions localizes the Ward operator to an integrable function. -/
theorem integrable_timeWardOperator_mul (hs : ContDiffOn ℝ 1 S {x | Function.Injective x})
    (hf : ContDiff ℝ 1 F) (hc : HasCompactSupport F) (ht : ∀ x ∈ tsupport F, Function.Injective x)
    (Δ : ℝ) : Integrable (fun x => timeWardOperator Δ S x * F x) volume := by
  have h : Continuous (fun x => timeWardOperator Δ S x * F x) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ tsupport F
    · exact (continuousAt_timeWardOperator hs Δ (ht x hx)).mul hf.continuous.continuousAt
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp only [hy, Pi.zero_apply, mul_zero]
  exact h.integrable_of_hasCompactSupport hc.mul_left

private theorem fderiv_local_product (hs : ContDiffOn ℝ 1 S {x | Function.Injective x})
    (hf : ContDiff ℝ 1 F) (ht : ∀ x ∈ tsupport F, Function.Injective x)
    (x v : Config 2 n) :
    fderiv ℝ (S * F) x v = S x * fderiv ℝ F x v + F x * fderiv ℝ S x v := by
  by_cases hx : x ∈ tsupport F
  · have hd := (hs.contDiffAt ((isOpen_distinct_config n).mem_nhds (ht x hx))).differentiableAt
      one_ne_zero
    rw [fderiv_mul hd (hf.differentiable one_ne_zero x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
  · have hz : x ∉ tsupport (S * F) := fun h => hx (tsupport_mul_subset_right h)
    rw [fderiv_of_notMem_tsupport ℝ hz, fderiv_of_notMem_tsupport ℝ hx,
      image_eq_zero_of_notMem_tsupport hx]
    simp

/-- The minus sign in the test derivative disappears upon integration.
The divergence adds 6 to the coefficient 2(Δ−3), leaving exactly 2Δ. -/
theorem integral_ward_by_parts (hs : ContDiffOn ℝ 1 S {x | Function.Injective x})
    (hf : ContDiff ℝ 1 F) (hc : HasCompactSupport F) (ht : ∀ x ∈ tsupport F, Function.Injective x)
    (Δ : ℝ) :
    (∫ x, S x * jointWardVariation Δ F x) = ∫ x, timeWardOperator Δ S x * F x := by
  have hh := contDiff_local_product hs hf ht
  have hh' : HasCompactSupport (S * F) := hc.mul_left
  have hk := integrable_timeWardOperator_mul hs hf hc ht Δ
  have hd := integrable_ward_derivative hh hh'
  have hm : Continuous (fun y : Config 2 n => ∑ i, y i 0) :=
    continuous_finsetSum _ fun i _ => (contDiff_apply_apply ℝ (n := 1) i 0).continuous
  have hi : Integrable (fun x => (6 * ∑ i, x i 0) * (S * F) x) volume :=
    ((continuous_const.mul hm).mul hh.continuous).integrable_of_hasCompactSupport hh'.mul_left
  have he (x : Config 2 n) : S x * jointWardVariation Δ F x =
      timeWardOperator Δ S x * F x -
        (fderiv ℝ (S * F) x (timeWardVelocity x) + (6 * ∑ i, x i 0) * (S * F) x) := by
    rw [fderiv_local_product hs hf ht]
    simp only [jointWardVariation, timeWardOperator, Pi.mul_apply]
    ring!
  simp_rw [he]
  rw [integral_sub (g := fun x => fderiv ℝ (S * F) x (timeWardVelocity x) +
    (6 * ∑ i, x i 0) * (S * F) x) hk (hd.add hi), integral_add hd hi, integral_ward_derivative hh hh',
    neg_add_cancel, sub_zero]

end UniqueCFT
end
