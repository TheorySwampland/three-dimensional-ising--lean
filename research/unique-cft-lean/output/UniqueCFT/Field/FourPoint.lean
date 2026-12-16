module

public import UniqueCFT.Field.FourPointIntegral
public import UniqueCFT.Field.RadialBump
import NonzeroQFT.HankelBump
import IsingI.Every

/-! Pointwise bounds for the negative connected four-point function of
each actual weak limit. A separate positive witness prevents a degenerate
kernel. Neither conclusion assumes scale or conformal covariance. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (unitBumpTest isUnitBumpAt_unitBumpTest)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {K : CorrelationKernel} {x : Config 2 4}

private theorem tendsto_pair_bump (hK : RepresentsSeparatedMoments μ K)
    (hx : Function.Injective x) {i j : Fin 4} (hij : i ≠ j) :
    Tendsto (fun r : Set.Ioi (0 : ℝ) =>
      mixedMoment μ ![unitBumpTest (x i) r r.2, unitBumpTest (x j) r r.2])
      atBot (𝓝 (K 2 ![x i, x j])) := by
  apply (tendsto_mixed_moment_unit_bump hK (injective_pair_of_injective hx hij)).congr
  intro r
  apply congrArg (mixedMoment μ (n := 2))
  funext k
  fin_cases k <;> rfl

/-- Shrinking all four probes together recovers the same pointwise
pairings as shrinking each pair of probes separately. -/
theorem tendsto_fourth_deficit_bump (hK : RepresentsSeparatedMoments μ K)
    (hx : Function.Injective x) :
    Tendsto (fun r : Set.Ioi (0 : ℝ) =>
      fourthMomentDeficit μ (fun i => unitBumpTest (x i) r r.2))
      atBot (𝓝 (fourthKernelDeficit K x)) := by
  have hp (i j : Fin 4) (hij : i ≠ j) := tendsto_pair_bump hK hx hij
  exact ((((hp 0 1 (by decide)).mul (hp 2 3 (by decide))).add
    ((hp 0 2 (by decide)).mul (hp 1 3 (by decide)))).add
    ((hp 0 3 (by decide)).mul (hp 1 2 (by decide)))).sub
    (tendsto_mixed_moment_unit_bump hK hx)

/-- The smeared form of the four-point comparison. This formulation is
independent of the mechanism proving the bound in a discrete model. -/
def FourthMomentBound (μ : FieldLaw) : Prop :=
  ∀ (f : Fin 4 → RealTest), (∀ i x, 0 ≤ f i x) → ∀ π : Equiv.Perm (Fin 4),
    0 ≤ fourthMomentDeficit μ f ∧
      fourthMomentDeficit μ f ≤ 2 * (mixedMoment μ ![f (π 0), f (π 1)] *
        mixedMoment μ ![f (π 2), f (π 3)])

/-- At every separated configuration the negative connected four-point
function lies between zero and twice any one of the three pairing products. -/
theorem FourthMomentBound.kernel (hm : FourthMomentBound μ)
    (hK : RepresentsSeparatedMoments μ K) (hx : Function.Injective x)
    (π : Equiv.Perm (Fin 4)) :
    0 ≤ fourthKernelDeficit K x ∧
      fourthKernelDeficit K x ≤ 2 * (K 2 ![x (π 0), x (π 1)] * K 2 ![x (π 2), x (π 3)]) := by
  have hb (r : Set.Ioi (0 : ℝ)) :=
    hm (fun i => unitBumpTest (x i) r r.2)
      (fun i => (isUnitBumpAt_unitBumpTest _ _ _).nonneg) π
  have hA := tendsto_pair_bump hK hx (i := π 0) (j := π 1) (π.injective.ne (by decide))
  have hB := tendsto_pair_bump hK hx (i := π 2) (j := π 3) (π.injective.ne (by decide))
  have hd := tendsto_fourth_deficit_bump hK hx
  exact ⟨ge_of_tendsto hd (Eventually.of_forall fun r => (hb r).1),
    le_of_tendsto_of_tendsto' hd ((hA.mul hB).const_mul 2) (fun r => (hb r).2)⟩

/-- A positive separated value exists for every variance-normalized
subsequential limit and every family of its smooth representatives. -/
theorem exists_fourth_kernel_pos (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) :
    ∃ y : Config 2 4, Function.Injective y ∧ 0 < fourthKernelDeficit K y := by
  obtain ⟨_, _, _, hκ, _⟩ :=
    IsingI.every_subsequential_limit_is_non_gaussian_qft_normalized ν p a μ hμ
  exact exists_fourth_kernel_pos_of_negative hκ hK

end UniqueCFT
end
