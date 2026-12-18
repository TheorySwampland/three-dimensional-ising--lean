module

public import StressTensor.Primary.Rotation.Limit
import StressTensor.Charge.Window.Test
public import UniqueCFT.Conformal.Diamond.Scale
import UniqueCFT.Conformal.VariationScale

/-! The affine cutoff agrees with the full linear generator on the test.
Under dilation, the determinant contributes minus three and the gain
contributes the magnetic dimension. -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary.Rotation

open Filter Matrix MeasureTheory QFTInfra.Foundation UniqueCFT
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Local
open scoped Topology ContDiff

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {M : ℕ} {f g : RealTest} {A : Tensor}

theorem field_product (hf : tsupport (f : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M:ℝ)})
    (A : Tensor) (i : Fin 3) :
    (fun y => Fourier.field M A i y * f y) = fun y => A.mulVec y i * f y := by
  funext y
  by_cases hy : f y = 0
  · rw [hy,mul_zero,mul_zero]
  rw [Fourier.field_apply M A (hf (subset_tsupport _ hy)).le]

theorem product_partial (f : RealTest) (A : Tensor) (x : Point 2) (i : Fin 3) :
    fderiv ℝ (fun y => A.mulVec y i * f y) x (Pi.single i 1) =
      A.mulVec x i * fderiv ℝ f x (Pi.single i 1) + A i i * f x := by
  let L : Point 2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp A.toLin'.toContinuousLinearMap
  have h (y : Point 2) : L y = A.mulVec y i := rfl
  have hd := L.hasFDerivAt (x := x) |>.fun_mul (f.differentiable x).hasFDerivAt
  change fderiv ℝ (fun y => L y * f y) _ _ = _
  rw [hd.fderiv]
  simp [h, Matrix.mulVec, mul_comm]

theorem field_ward (hf : tsupport (f : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M:ℝ)})
    (A : Tensor) (γ : ℝ) (x : Point 2) :
    (wardTest 0 (Fourier.field M A) f + γ • f) x =
      -fderiv ℝ f x (A.mulVec x) + (γ - A.trace) * f x := by
  have hd : ∑ i, A.mulVec x i * fderiv ℝ f x (Pi.single i 1) =
      fderiv ℝ f x (A.mulVec x) := by
    have he (y : Point 2) : ∑ i, y i • (Pi.single i 1 : Point 2) = y := by
      ext
      simp [Pi.single_apply]
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg (fderiv ℝ f x) (he (A.mulVec x))
  have hprod (i : Fin 3) : fderiv ℝ (fun y => Fourier.field M A i y * f y) x (Pi.single i 1) =
      A.mulVec x i * fderiv ℝ f x (Pi.single i 1) + A i i * f x := by
    rw [field_product hf]
    exact product_partial f A x i
  rw [add_apply, smul_apply, smul_eq_mul, Charge.Window.ward_apply]
  simp only [hprod, Finset.sum_add_distrib, hd,
    ← Finset.sum_mul, Matrix.trace, Matrix.diag_apply]
  ring

theorem trace_skew (hA : A.transpose = -A) : A.trace = 0 := by
  have he := Matrix.trace_transpose A
  rw [hA,Matrix.trace_neg] at he
  linarith


open Diamond (scaleTest scaleTest_apply scaleTest_dilation)

theorem dilation_deriv (hf : tsupport (f : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M:ℝ)})
    (Δ : ℝ) (x : Point 2) :
    HasDerivAt (fun t => scaleTest Δ t f x)
      ((wardTest 0 (Fourier.field M 1) f + Δ • f) x) 0 := by
  have hu := ((hasDerivAt_id' (0:ℝ)).neg.exp).smul_const x
  have hv := ((f.differentiable _).hasFDerivAt.comp_hasDerivAt 0 hu)
  have hw := (((hasDerivAt_id' (0:ℝ)).mul_const (Δ-3)).exp).fun_mul hv
  simp only [Function.comp_def,Pi.neg_apply,zero_mul,neg_zero,Real.exp_zero,one_mul,one_smul,
    neg_one_smul,map_neg] at hw
  simp only [scaleTest_apply,field_ward hf,Matrix.trace_one,Fintype.card_fin,
    Matrix.one_mulVec]
  exact hw.congr_deriv (by push_cast; ring)

theorem pairing_dilation (h : IsMagneticCFTLimit ν z μ R Δ)
    (hf : tsupport (f : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M:ℝ)}) :
    Fourier.pairing μ f (wardTest 0 (Fourier.field M 1) f + Δ • f) = 0 := by
  refine pairing_zero (P := fun t => scaleTest Δ t f) h.1 ?_ (Diamond.scaleTest_zero Δ f)
    (dilation_deriv hf Δ) (r := 2*(M:ℝ)+1) (by positivity) ?_ ?_
  · simp only [scaleTest_apply]
    have hm : ContDiff ℝ 1 (fun q : ℝ × Point 2 => Real.exp (-q.1) • q.2) := by fun_prop
    have hg : ContDiff ℝ 1 (fun q : ℝ × Point 2 => Real.exp (q.1 * (Δ-3))) := by fun_prop
    exact hg.mul ((f.smooth 1).comp hm)
  · have hp : ∀ᶠ t in 𝓝 (0:ℝ), 1/2 < Real.exp (-t) :=
      (Real.continuous_exp.comp continuous_neg).continuousAt.eventually
        (lt_mem_nhds (by norm_num : (1:ℝ)/2 < Real.exp (-(0:ℝ))))
    filter_upwards [hp] with t ht y hy
    rw [scaleTest_apply]
    apply mul_eq_zero_of_right
    by_contra hn
    have he : ‖Real.exp (-t) • y‖ < (M:ℝ) := hf (subset_tsupport _ hn)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at he
    linarith only [he,hy,mul_le_mul_of_nonneg_right ht.le (norm_nonneg y)]
  intro t
  rw [scaleTest_dilation]
  exact fieldCosine_normalizedDilation h.2.2.1.1 (Real.exp_pos _) f

end StressTensor.Primary.Rotation
end
