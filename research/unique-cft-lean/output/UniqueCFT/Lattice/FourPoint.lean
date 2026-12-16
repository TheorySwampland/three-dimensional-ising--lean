module

public import UniqueCFT.Field.FourPoint
import PositiveFourth.Expansion
import IsingI.FourPoint.Bound
import IsingI.Shape.Permutation
import IsingI.Moments

/-! The switching bound survives arbitrary nonnegative smearings on each
lattice. The passage to a weak field limit uses only moment convergence
at orders two and four. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory Filter
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (NormalizationProbe cutoffSpinCorrelation cutoffFourthDeficit spinCorrelation
   hasSum_fourthDeficit_probeFieldLaw)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FourthPairing (hasSum_pair)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

/-- Every pairing bounds the cutoff deficit, including lattice contacts. -/
private theorem cutoff_deficit_le_pair
    (ν : ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState) (p : NormalizationProbe)
    (b : ℝ) (z : Fin 4 → ConstructiveQFT.Model.Ising3D.ScalingLimit.Site) (π : Equiv.Perm (Fin 4)) :
    cutoffFourthDeficit ν p b z ≤
      2 * (cutoffSpinCorrelation ν.val p b ![z (π 0), z (π 1)] *
           cutoffSpinCorrelation ν.val p b ![z (π 2), z (π 3)]) := by
  let c := (ConstructiveQFT.Model.Ising3D.ScalingLimit.normalization ν p b)⁻¹ * b ^ 3
  have hc (i j : Fin 4) :
      cutoffSpinCorrelation ν.val p b ![z i, z j] = c ^ 2 * spinCorrelation ν (z j - z i) := by
    simp only [cutoffSpinCorrelation, Fin.prod_univ_two',
      ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState.correlate, c]
  have h : IsingI.spinDeficit ν z ≤
      2 * (spinCorrelation ν (z (π 1) - z (π 0)) * spinCorrelation ν (z (π 3) - z (π 2))) := by
    refine (IsingI.spinDeficit_le_minPair ν z).trans ?_
    rw [← IsingI.Shape.minPair_perm ν z π]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  rw [IsingI.cutoffFourthDeficit_eq, hc, hc]
  exact (mul_le_mul_of_nonneg_left h (show 0 ≤ c ^ 4 by positivity)).trans_eq (by
    unfold c
    ring)

/-- At every positive mesh the smeared deficit is bounded by twice the
product of the two covariance smearings in any prescribed pairing. -/
theorem lattice_fourth_moment_bounds (ν : CriticalState) (p : NormalizationTest)
    {b : ℝ} (hb : 0 < b) (f : Fin 4 → RealTest) (hf : ∀ i x, 0 ≤ f i x)
    (π : Equiv.Perm (Fin 4)) :
    let η := normalizedFieldLaw ν p b
    0 ≤ fourthMomentDeficit η f ∧
      fourthMomentDeficit η f ≤ 2 * (mixedMoment η ![f (π 0), f (π 1)] *
        mixedMoment η ![f (π 2), f (π 3)]) := by
  let q := IsingI.asProbe p
  have hd := hasSum_fourthDeficit_probeFieldLaw ν q hb f
  have hp := (hasSum_pair ν q hb f π).mul_left 2
  have h0 (z : Fin 4 → Site) : 0 ≤ ∏ i, f i (latticePoint b (z i)) :=
    Finset.prod_nonneg fun i _ => hf i _
  constructor
  · refine ge_of_tendsto hd (Eventually.of_forall fun A => ?_)
    exact Finset.sum_nonneg fun z _ => mul_nonneg
      (ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState.cutoffFourthDeficit_nonneg
        ν q b z) (h0 z)
  · refine le_of_tendsto_of_tendsto' hd hp (fun A => Finset.sum_le_sum fun z _ => ?_)
    exact (mul_le_mul_of_nonneg_right (cutoff_deficit_le_pair ν q b z π)
      (h0 z)).trans_eq (mul_assoc _ _ _)

/-- The comparison holds for all nonnegative Schwartz windows of the
prescribed limit law, including coincident tests. -/
theorem fourth_moment_bounds (hμ : IsSubsequentialScalingLimit ν p a μ) (f : Fin 4 → RealTest)
    (hf : ∀ i x, 0 ≤ f i x) (π : Equiv.Perm (Fin 4)) :
    0 ≤ fourthMomentDeficit μ f ∧
      fourthMomentDeficit μ f ≤ 2 * (mixedMoment μ ![f (π 0), f (π 1)] *
        mixedMoment μ ![f (π 2), f (π 3)]) := by
  have hm := (IsingI.mixed_moments_converge ν p a μ hμ).1
  have hp (i j : Fin 4) := (hm 2 ![f i, f j]).2.2
  have hd := ((((hp 0 1).mul (hp 2 3)).add ((hp 0 2).mul (hp 1 3))).add
    ((hp 0 3).mul (hp 1 2))).sub (hm 4 f).2.2
  have hb (j : ℕ) := lattice_fourth_moment_bounds ν p (hμ.1.1 j) f hf π
  exact ⟨ge_of_tendsto hd (Eventually.of_forall fun j => (hb j).1),
    le_of_tendsto_of_tendsto' hd
      (((hp (π 0) (π 1)).mul (hp (π 2) (π 3))).const_mul 2) (fun j => (hb j).2)⟩

/-- The switching comparison in the form required by the continuum argument. -/
theorem fourth_moment_bound_of_limit (hμ : IsSubsequentialScalingLimit ν p a μ) :
    FourthMomentBound μ :=
  fourth_moment_bounds hμ

/-- Pointwise comparison for the limiting Ising kernels. -/
theorem fourth_kernel_bounds {K : CorrelationKernel} {x : QFTInfra.Foundation.Config 2 4}
    (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) (hx : Function.Injective x)
    (π : Equiv.Perm (Fin 4)) :
    0 ≤ fourthKernelDeficit K x ∧
      fourthKernelDeficit K x ≤ 2 * (K 2 ![x (π 0), x (π 1)] * K 2 ![x (π 2), x (π 3)]) :=
  (fourth_moment_bound_of_limit hμ).kernel hK hx π

end UniqueCFT
end
