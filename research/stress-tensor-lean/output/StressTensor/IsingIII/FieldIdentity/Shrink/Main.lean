module

public import UniqueCFT.Conformal.Diamond.Scale
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Shrinking a signed spacetime test -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.FieldIdentity

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Diamond (scaleTest scaleTest_apply integral_pushScale)
open scoped Topology

theorem scale_compact {f : RealTest} (hf : HasCompactSupport (f : Point 2 → ℝ)) (r : ℝ) :
    HasCompactSupport (scaleTest 0 (Real.log r) f : Point 2 → ℝ) := by
  rw [show (scaleTest 0 (Real.log r) f : Point 2 → ℝ) =
      fun x => Real.exp (Real.log r * (0 - 3)) * f (Real.exp (-Real.log r) • x) from
    funext (scaleTest_apply _ _ _)]
  exact (hf.comp_smul (Real.exp_pos (-Real.log r)).ne').mul_left
    (f := fun _ => Real.exp (Real.log r * (0 - 3)))

/-- The density Jacobian cancels on changing variables. The resulting
vector integral is continuous at scale zero on a fixed compact support. -/
theorem scale_integral_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {f : RealTest} (hf : HasCompactSupport (f : Point 2 → ℝ))
    (V : Point 2 → E) (hV : Continuous V) :
    Tendsto (fun r : ℝ => ∫ x, (scaleTest 0 (Real.log r) f x : ℂ) • V x)
      (𝓝[>] 0) (𝓝 (((∫ x, f x : ℝ) : ℂ) • V 0)) := by
  let W (r : ℝ) (x : Point 2) := f x • V (r • x)
  have hw : Continuous W.uncurry :=
    (f.continuous.comp continuous_snd).smul (hV.comp (continuous_fst.smul continuous_snd))
  have hc : Continuous fun r => ∫ x, W r x := by
    apply continuousOn_univ.mp
    refine continuousOn_integral_of_compact_support (f := W) hf.isCompact hw.continuousOn ?_
    intro r x _ hx
    simp only [W, image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have h₀ : (∫ x, W 0 x) = (∫ x, f x) • V 0 := by
    simp only [W, zero_smul, integral_smul_const]
  simp only [Complex.coe_smul]
  rw [← h₀]
  refine ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  simp only [W, scaleTest, mul_zero, Real.exp_zero, one_smul, Real.exp_log hr,
    integral_pushScale hr]

end StressTensor.IsingIII.FieldIdentity
