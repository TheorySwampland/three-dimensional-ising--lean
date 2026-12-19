module

public import StressTensor.IsingIII.EvenCurrent.Change.Frame
import UniqueCFT.Conformal.ObservationBoundChange

/-! Exact change of variables for a Cartesian flux. The covariance
hypothesis is used only on the open annulus supporting the original
cutoff derivatives. The transformed derivatives kill the inverse pole. -/

@[expose] public section
namespace StressTensor.IsingIII.EvenCurrent

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT UniqueCFT.Observation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RadialSpin.Odd
open scoped Topology

variable {χ ψ : RealTest} {b : Point 2} {m : ℕ}

private theorem integral_change {P Q : Point 2 → ℝ}
    (hp : ∀ y, specialDenom (-b) y ≤ 0 → P y = 0)
    (hq : ∀ x, specialDenom b x ≤ 0 → Q x = 0)
    (he : ∀ x, 0 < specialDenom b x →
      specialDenom b x ^ (-(3 : ℝ)) * P (specialMap b x) = Q x) :
    (∫ y, P y) = ∫ x, Q x := by
  have hc := integral_specialMap b 3 (fun _ => 1) P
  simp only [one_mul, sub_self, Real.rpow_zero] at hc
  have hs : (∫ y in specialDomain (-b), P y) = ∫ y, P y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => hp y (le_of_not_gt hy)
  rw [← hs, ← hc]
  refine (setIntegral_congr_fun (g := Q) (measurableSet_specialDomain _) ?_).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hq x (le_of_not_gt hx))
  exact fun x hx => he x hx

/-- The frame weight needs to be regular only where the cutoff varies. -/
theorem weighted_partial_integrable (hχ : Cutoff χ)
    (hb : ∀ x, radius x < 1 / 4 → 0 < specialDenom b x)
    (v : Rank.Index m) (i : Fin 3) (f : Rank.Index m → Point 2 → ℝ)
    (hf : ∀ w, Continuous (f w)) :
    Integrable (fun x => (∑ w, frameWeight b x v w * f w x) * partialTest i χ x) := by
  simp only [Finset.sum_mul]
  refine integrable_finsetSum _ fun w _ => ?_
  have hs : Function.support (fun x => frameWeight b x v w * f w x * partialTest i χ x) ⊆
      tsupport ⇑(partialTest i χ) := by
    intro x hx
    exact subset_tsupport _ (fun he => hx (mul_eq_zero_of_right _ he))
  refine (integrableOn_iff_integrable_of_support_subset hs).mp
    (ContinuousOn.integrableOn_compact (Ward.partial_compact i hχ.compact) ?_)
  intro x hx
  have hc : ContinuousAt (fun z => frameWeight b z v w) x :=
    (contDiffAt_frameWeight (hb x (hχ.support i hx).2) v w).continuousAt.comp
      (f := fun z => (b, z)) (continuousAt_const.prodMk continuousAt_id)
  exact ((hc.mul (hf w).continuousAt).mul (partialTest i χ).continuous.continuousAt).continuousWithinAt

/-- Move the flux to the original annulus. Only the free tensor slots
retain frame weights after contracting the flux index with the gradient. -/
theorem change_flux (hχ : Cutoff χ) (hc : HasCompactSupport ⇑ψ)
    (hb : ∀ x, radius x < 1 / 4 → 0 < specialDenom b x)
    (hp : ∀ y, specialDenom (-b) y ≤ 0 → ∀ i, partialTest i ψ y = 0)
    (hd : ∀ x, 0 < specialDenom b x → ∀ k, partialTest k ψ (specialMap b x) =
      specialDenom b x * ∑ i, localFrame b x k i * partialTest i χ x)
    {m : ℕ} (F G : Fin 3 → Rank.Index m → Point 2 → ℝ)
    (hf : ∀ i w, Continuous (F i w)) (hg : ∀ i w, Continuous (G i w))
    (he : ∀ x, 1 / 8 < radius x → radius x < 1 / 4 → ∀ k v,
      G k v (specialMap b x) = specialDenom b x ^ ((m : ℝ) + 2) *
        ∑ j, localFrame b x k j * ∑ w, (∏ a, localFrame b x (v a) (w a)) * F j w x)
    (v : Rank.Index m) :
    (∑ k, ∫ y, G k v y * partialTest k ψ y) =
      ∑ i, ∫ x, (∑ w, frameWeight b x v w * F i w x) * partialTest i χ x := by
  have hgi (k : Fin 3) : Integrable (fun y => G k v y * partialTest k ψ y) :=
    ((hg k v).mul (partialTest k ψ).continuous).integrable_of_hasCompactSupport
      (Ward.partial_compact k hc).mul_left
  rw [← integral_finsetSum _ fun k _ => hgi k,
    ← integral_finsetSum _ fun i _ => weighted_partial_integrable hχ hb v i (F i) (hf i)]
  have hz (x : Point 2) (hx : ¬(1 / 8 < radius x ∧ radius x < 1 / 4)) (i : Fin 3) :
      partialTest i χ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hχ.support i h))
  apply integral_change (b := b)
  · intro y hy
    simp only [hp y hy, mul_zero, Finset.sum_const_zero]
  · intro x hx
    have hn : ¬(1 / 8 < radius x ∧ radius x < 1 / 4) := fun h => not_lt.mpr hx (hb x h.2)
    simp only [hz x hn, mul_zero, Finset.sum_const_zero]
  · intro x hx
    by_cases hn : 1 / 8 < radius x ∧ radius x < 1 / 4
    · simp only [hd x hx, he x hn.1 hn.2]
      exact frame_flux hx v (fun i w => F i w x) (fun i => partialTest i χ x)
    simp only [hd x hx, hz x hn, mul_zero, Finset.sum_const_zero]

end StressTensor.IsingIII.EvenCurrent
