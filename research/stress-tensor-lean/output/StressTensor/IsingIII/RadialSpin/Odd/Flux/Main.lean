module

public import StressTensor.IsingIII.RadialSpin.Odd.Flux.Algebra
public import StressTensor.IsingIII.RadialSpin.Odd.Flux.Test
import StressTensor.Lower.Velocity

/-! Test the two conservation laws with the same two coordinate factors
times a derivative of the cutoff. The Hessian terms agree by commutation
of mixed partial derivatives, so the two linear fluxes satisfy balance
without extending the kernel across a singularity. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd.Flux

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {C : Kernel} {U : Set (Point 2)} {χ : RealTest}

/-- The balance identity uses only test functions supported in U. -/
theorem balance (hC : ∀ a b i j, ContinuousOn (C a b i j) U)
    (hL : LeftDiv C U) (hR : RightDiv C U)
    (hc : HasCompactSupport (χ : Point 2 → ℝ))
    (hs : ∀ i, tsupport ⇑(partialTest i χ) ⊆ U) : Balance (left C χ) (right C χ) := by
  intro a b c j
  let M := fun i s => ∫ x, C s b i j x * (x a * x c * partialTest s (partialTest i χ) x)
  have hl : right C χ c a b j + right C χ a c b j + (∑ i, ∑ s, M i s) = 0 := by
    unfold right
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi := Ward.partial_compact i hc
    exact (quadratic_sum hi (v := fun s => C s b i j) (fun s => hC s b i j) (hs i) a c).symm.trans
      (hL b i j _ (quadratic_compact hi a c) ((quadratic_support hi a c).trans (hs i)))
  have hr : left C χ c b a j + left C χ a b c j + (∑ s, ∑ i, M i s) = 0 := by
    unfold left
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s _ => ?_
    have hcomm (i : Fin 3) : M i s =
        ∫ x, C s b i j x * (x a * x c * partialTest i (partialTest s χ) x) := by
      simp_rw [M, Lower.partial_commute χ _ s i]
    simp_rw [hcomm]
    have hi := Ward.partial_compact s hc
    exact (quadratic_sum hi (v := fun i => C s b i j) (fun i => hC s b i j) (hs s) a c).symm.trans
      (hR s b j _ (quadratic_compact hi a c) ((quadratic_support hi a c).trans (hs s)))
  rw [Finset.sum_comm] at hr
  exact add_right_cancel (hl.trans hr.symm)

theorem right_symm (hJ : ∀ x ∈ U, ∀ a b i j, C a b i j x = C b a i j x)
    (hs : ∀ i, tsupport ⇑(partialTest i χ) ⊆ U) (a b c j : Fin 3) :
    right C χ a b c j = right C χ a c b j := by
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  by_cases hx : x ∈ U
  · rw [hJ x hx]
  · rw [image_eq_zero_of_notMem_tsupport (mt (@hs i x) hx), mul_zero, mul_zero, mul_zero]

theorem left_trace (hC : ∀ a b i j, ContinuousOn (C a b i j) U)
    (hT : ∀ x ∈ U, ∀ a b, ∑ j, C a b j j x = 0)
    (hc : HasCompactSupport (χ : Point 2 → ℝ))
    (hs : ∀ i, tsupport ⇑(partialTest i χ) ⊆ U) (a b : Fin 3) :
    ∑ j, left C χ a b j j = 0 := by
  unfold left
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [← integral_finsetSum _ (fun j _ =>
    integrable_weight (hC s b j j) (continuous_apply a) (Ward.partial_compact s hc) (hs s))]
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  simp only [Pi.zero_apply, ← Finset.sum_mul]
  by_cases hx : x ∈ U
  · rw [hT x hx, zero_mul]
  · rw [image_eq_zero_of_notMem_tsupport (mt (@hs s x) hx), mul_zero, mul_zero]

/-- Vanishing current rotation charges imply vanishing stress dilation
charge on every pair of current indices. -/
theorem dilation_zero (hC : ∀ a b i j, ContinuousOn (C a b i j) U)
    (hJ : ∀ x ∈ U, ∀ a b i j, C a b i j x = C b a i j x)
    (hT : ∀ x ∈ U, ∀ a b, ∑ j, C a b j j x = 0)
    (hL : LeftDiv C U) (hR : RightDiv C U)
    (hc : HasCompactSupport (χ : Point 2 → ℝ))
    (hs : ∀ i, tsupport ⇑(partialTest i χ) ⊆ U)
    (hr : ∀ a b i j, left C χ a b i j = left C χ b a i j) (a b : Fin 3) :
    ∑ j, right C χ j a b j = 0 :=
  (balance hC hL hR hc hs).dilation_zero (right_symm hJ hs) (left_trace hC hT hc hs) hr a b

end StressTensor.IsingIII.RadialSpin.Odd.Flux
