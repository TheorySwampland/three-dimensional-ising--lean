module

public import UniqueCFT.Conformal.Domain.PlaneBoundaryFrequency
public import UniqueCFT.Conformal.Domain.PlaneBoundaryWord
public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43WickRotateFourierLaplaceBridge
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Ring

/-! Factorization in the original point momenta. Individual energies
can have either sign. The positivity assumption is imposed only on
their successive tails, as in the OS frequency quotient. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open OSReconstruction MeasureTheory QFTInfra.Foundation QFTModel.Ising3D

variable {n m : ℕ}

/-- The original time energy and spatial momentum of one point. -/
def pointWave (x ξ : Point 2) : ℂ :=
  damping (x 0) (ξ 0) * Complex.exp (Complex.I *
    ∑ j : Fin 2, (x j.succ : ℂ) * (ξ j.succ : ℂ))

def pointLaplace (f : RealTest) (ξ : Point 2) : ℂ :=
  ∫ x : Point 2, pointWave x ξ * (f x : ℂ)

def wordLaplace (v : OrderedTest n) (ξ : Config 2 n) : ℂ :=
  ∏ i, pointLaplace (v.f i) (ξ i)

private theorem pointWave_eq (x ξ : Point 2) :
    Complex.exp (Complex.I * ∑ j : Fin 3, wickRotatePoint x j * (ξ j : ℂ)) =
      pointWave x ξ := by
  rw [Fin.sum_univ_succ]
  simp only [wickRotatePoint, ite_true, Fin.succ_ne_zero, ite_false]
  rw [pointWave, damping, ← Complex.exp_add, mul_add, ← mul_assoc, ← mul_assoc,
    Complex.I_mul_I, neg_one_mul, neg_mul]

theorem tail_positive {ξ : Config 2 (m+1)}
    (hξ : momenta ξ ∈ section43PositiveEnergyRegion 2 (m+1)) :
    momenta (Fin.tail ξ) ∈ section43PositiveEnergyRegion 2 m := by
  intro i
  have h := hξ i.succ
  simp only [momenta, ContinuousLinearEquiv.trans_apply,
    section43CumulativeTailMomentumCLE_apply, ite_true, flattenCLEquivReal_apply,
    Equiv.symm_apply_apply] at h ⊢
  rw [Fin.sum_univ_succ] at h
  have hi : ¬i.val + 1 ≤ 0 := by omega
  simpa only [Fin.val_zero, Fin.val_succ, hi, ite_false,
    Nat.succ_le_succ_iff, zero_add, Fin.tail] using h

theorem laplace_word (v : OrderedTest n) {ξ : Config 2 n}
    (hξ : momenta ξ ∈ section43PositiveEnergyRegion 2 n) :
    section43FourierLaplaceIntegral 2 n ⟨(orderedSource v).f, (orderedSource v).ordered⟩
      (momenta ξ) = wordLaplace v ξ := by
  rw [section43FourierLaplaceIntegral_eq_wickRotatePhaseIntegral_of_mem_positiveEnergy
    _ _ _ _ hξ]
  unfold wordLaplace pointLaplace
  rw [← integral_fin_nat_prod_volume_eq_prod (E := fun _ => Point 2)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [momenta, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply,
    orderedSource, product_apply, Complex.ofReal_prod, Finset.prod_mul_distrib]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [flattenCLEquiv_apply, flattenCLEquivReal_apply, Equiv.symm_apply_apply]
  rw [Finset.mul_sum, Complex.exp_sum]
  exact congrArg (· * _) (Finset.prod_congr rfl fun i _ => pointWave_eq (x i) (ξ i))

theorem Matches.wordLaplace_eq {v : OrderedTest m} {ψ : Test 2 m}
    (hψ : Matches (orderedSource v) ψ) {ξ : Config 2 m}
    (hξ : momenta ξ ∈ section43PositiveEnergyRegion 2 m) :
    wordLaplace v ξ = physics ψ ξ := by
  rw [← laplace_word v hξ, ← frequency_momenta]
  exact (hψ.representative _ hξ).symm

end UniqueCFT.GNS.Spectrum.Wick
end
