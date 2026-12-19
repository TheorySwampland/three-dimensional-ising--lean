module

public import StressTensor.IsingIII.RadialSpin.Odd.Collision.Conservation
public import StressTensor.IsingIII.RadialSpin.Odd.Flux.Main
public import StressTensor.IsingIII.RadialSpin.Odd.Cutoff.Reflection
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! On the annulus the current rotation test and the stress dilation
test are two moments of the same conserved kernel. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd

open MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Collision

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {J T : Field μ} {d : ℝ}

/-- Under central reflection both the coordinate and the cutoff
derivative change sign, keeping their product fixed. -/
theorem Collision.right_eq_degree (hJ : Conserved hμ hcf.1 d J) (hT : Conserved hμ hcf.1 3 T)
    {χ : RealTest} (hχ : Cutoff χ) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/1024)
    {Y : Space μ} (hY : UniqueCFT.Radial.Primary hμ hcf.1 d Y) (a b c j : Fin 3) :
    Flux.right (kernelDegree hμ hcf.1 d 3 J T s Y) χ a b c j =
      moment hμ hcf.1 3 T s χ (insertAt hμ hcf.1 d (J b c) 0 s) Y.val (fun x => x a) j := by
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [Pi.neg_apply, hχ.partial_neg, neg_mul_neg]
  by_cases hx : x ∈ tsupport ⇑(partialTest i χ)
  · exact congrArg (· * (x a * partialTest i χ x))
      (kernel_swap_degree hμ hcf hJ hT hs hs' hY (hχ.support i hx).2 b c i j)
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero, mul_zero]

/-- Vanishing rotation charges of the current against the stress imply
vanishing dilation charge of the stress against each current component. -/
theorem dilation_of_rotation_degree (hJ : Conserved hμ hcf.1 d J)
    (hT : Conserved hμ hcf.1 3 T) (ht : ∑ i, T i i = 0) {χ : RealTest} (hχ : Cutoff χ)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/1024) {Y : Space μ}
    (hY : UniqueCFT.Radial.Primary hμ hcf.1 d Y)
    (hr : ∀ a b i j, rotation hμ hcf.1 d J s χ (insertAt hμ hcf.1 3 (T i j) 0 s) Y.val a b = 0)
    (a b : Fin 3) :
    dilation hμ hcf.1 T s χ (insertAt hμ hcf.1 d (J a b) 0 s) Y.val = 0 := by
  have hz := Flux.dilation_zero (C := kernelDegree hμ hcf.1 d 3 J T s Y) (U := annulus) (χ := χ)
    (fun c k i j => (continuous_kernel_degree hμ hcf hJ T s Y c k i j).continuousOn)
    (fun _ _ c k _ _ => by unfold kernelDegree; rw [hJ.symm c k])
    (fun x _ => kernel_trace_degree hμ hcf hJ ht s Y x)
    (left_div_degree hμ hcf hJ hT hs hs' Y) (right_div_degree hμ hcf hJ hT hs hs' hY)
    hχ.compact hχ.support (fun c k i j => sub_eq_zero.mp (hr c k i j)) a b
  exact (Finset.sum_congr rfl fun j _ =>
    (right_eq_degree hμ hcf hJ hT hχ hs hs' hY j a b j).symm).trans hz

theorem Collision.right_eq (hJ : Conserved hμ hcf.1 3 J) (hT : Conserved hμ hcf.1 3 T)
    {χ : RealTest} (hχ : Cutoff χ) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/1024)
    {Y : Space μ} (hY : UniqueCFT.Radial.Primary hμ hcf.1 3 Y) (a b c j : Fin 3) :
    Flux.right (kernel hμ hcf.1 J T s Y) χ a b c j =
      moment hμ hcf.1 3 T s χ (insertAt hμ hcf.1 3 (J b c) 0 s) Y.val (fun x => x a) j :=
  right_eq_degree hμ hcf hJ hT hχ hs hs' hY a b c j

theorem dilation_of_rotation (hJ : Conserved hμ hcf.1 3 J) (hT : Conserved hμ hcf.1 3 T)
    (ht : ∑ i, T i i = 0) {χ : RealTest} (hχ : Cutoff χ) {s : ℝ} (hs : 0 < s)
    (hs' : s ≤ 1/1024) {Y : Space μ} (hY : UniqueCFT.Radial.Primary hμ hcf.1 3 Y)
    (hr : ∀ a b i j, rotation hμ hcf.1 3 J s χ (insertAt hμ hcf.1 3 (T i j) 0 s) Y.val a b = 0)
    (a b : Fin 3) :
    dilation hμ hcf.1 T s χ (insertAt hμ hcf.1 3 (J a b) 0 s) Y.val = 0 :=
  dilation_of_rotation_degree hμ hcf hJ hT ht hχ hs hs' hY hr a b

end StressTensor.IsingIII.RadialSpin.Odd
