module

public import UniqueCFT.Conformal.Modular.Bisognano.Kernel
public import UniqueCFT.Conformal.Diamond.BoostGroup
public import UniqueCFT.Conformal.Spectrum.Reflection
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The two real edges of the complex boost strip are the ordinary
boost and the boost followed by the edge reflection. Both preserve
the full product volume. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Bisognano

open Matrix MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Diamond GNS.Spectrum
open scoped Real

variable {n : ℕ}

theorem rotated_lower (t : ℝ) (x : Point 2) (j : Fin 3) :
    rotated t x j = (boostEquiv 0 t x j : ℂ) := by
  change _ = ((boostMatrix 0 t *ᵥ x) j : ℂ)
  fin_cases j <;> norm_num [rotated, boostMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem rotated_upper (t : ℝ) (x : Point 2) (j : Fin 3) :
    rotated ((t : ℂ) + π * Complex.I) x j =
      (Edge.signed Edge.realSign (boostEquiv 0 t x) j : ℂ) := by
  rw [Edge.signed_apply]
  split <;> simp only [Complex.ofReal_neg, ← rotated_lower] <;>
    fin_cases j <;> simp_all [rotated, Edge.realSign, Complex.cosh_add_pi_mul_I,
      Complex.sinh_add_pi_mul_I, neg_mul] <;> ring

def wordTest (f : Fin n → RealTest) : Test 2 n :=
  SchwartzMap.productTensor fun i => SchwartzMap.postcompCLM Complex.ofRealCLM (f i)

theorem wordTest_apply (f : Fin n → RealTest) (x : Config 2 n) :
    wordTest f x = ((∏ i, f i (x i) : ℝ) : ℂ) := by
  rw [wordTest, SchwartzMap.productTensor_apply, Complex.ofReal_prod]
  rfl

private theorem kernel_change (u : GNS.WedgeWord n) (z : ℂ)
    (e : Point 2 ≃L[ℝ] Point 2) (he : MeasurePreserving e volume volume)
    (hz : ∀ x j, rotated z x j = (e x j : ℂ)) (f : Fin n → RealTest)
    (hf : ∀ i x, f i (e x) = u.f i x) (p : Config 2 n) :
    (∫ x, wordTest f x * Complex.exp (Complex.I * (↑(∑ i, ∑ j, p i j * x i j : ℝ) : ℂ))) =
      kernel u z p := by
  let L : Config 2 n ≃L[ℝ] Config 2 n := ContinuousLinearEquiv.piCongrRight fun _ => e
  have hL : MeasurePreserving L volume volume := volume_preserving_pi fun _ => he
  rw [← hL.integral_comp L.toHomeomorph.measurableEmbedding, kernel]
  apply integral_congr_ae
  filter_upwards with x
  have hl (i : Fin n) : L x i = e (x i) := rfl
  simp only [wordTest_apply, GNS.WedgeWord.product_apply, hl, hf, exponent, hz,
    Complex.ofReal_sum, Complex.ofReal_mul]

theorem kernel_lower (u : GNS.WedgeWord n) (t : ℝ) (p : Config 2 n) :
    (∫ x, wordTest (boostTest 0 t ∘ u.f) x *
      Complex.exp (Complex.I * (↑(∑ i, ∑ j, p i j * x i j : ℝ) : ℂ))) = kernel u t p := by
  refine kernel_change u t _ (boost_preserving 0 t) (rotated_lower t) _ ?_ p
  intro i x
  rw [Function.comp_apply, boostTest_apply, ContinuousLinearEquiv.symm_apply_apply]

theorem kernel_upper (u : GNS.WedgeWord n) (t : ℝ) (p : Config 2 n) :
    (∫ x, wordTest (reflectionTest ∘ boostTest 0 t ∘ u.f) x *
      Complex.exp (Complex.I * (↑(∑ i, ∑ j, p i j * x i j : ℝ) : ℂ))) =
        kernel u ((t : ℂ) + π * Complex.I) p := by
  let e := (boostEquiv 0 t).trans (Edge.signed Edge.realSign)
  have he : MeasurePreserving e volume volume :=
    (Edge.signed_volume _).comp (boost_preserving 0 t)
  refine kernel_change u _ e he (rotated_upper t) _ ?_ p
  intro i x
  change reflectionTest (boostTest 0 t (u.f i))
    (Edge.signed Edge.realSign (boostEquiv 0 t x)) = _
  rw [reflectionTest_apply, Edge.signed_real, reflection_twice, boostTest_apply,
    ContinuousLinearEquiv.symm_apply_apply]

end UniqueCFT.Modular.Bisognano
end
