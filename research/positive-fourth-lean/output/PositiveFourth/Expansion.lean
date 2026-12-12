module

public import PositiveFourth.Spin
public import PositiveFourth.Deficit
import NonzeroQFT.Magnetization
import NonzeroQFT.OSCutoffProduct
import NonzeroQFT.OSTensorPower
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! An absolutely summable expansion over all ordered lattice quadruples.
All three pairings use the same index set and the same product of tests. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory

variable (ν : CriticalState) (p : NormalizationProbe) {a : ℝ}

/-- Evaluate A's absolutely convergent lattice expansion on a real tensor.
There is no support condition on the Schwartz functions. -/
theorem hasSum_mixedMoment_probeFieldLaw (ha : 0 < a) {n : ℕ} (f : Fin n → RealTest) :
    HasSum (fun z : Fin n → Site => cutoffSpinCorrelation ν.val p a z *
      ∏ i, f i (latticePoint a (z i))) (mixedMoment (probeFieldLaw ν p a) f) := by
  obtain ⟨t, ht⟩ := exists_realTensor n f
  have h := hasSum_cutoffSpinCorrelation ν.val p a t (summable_norm_joint_latticePoint ha n t)
  rw [cutoffJointMoment_eq_mixedMoment ν.val p (isMagnetizationAtMesh ha) f t ht] at h
  simpa only [ht, ← Complex.ofReal_mul, Complex.reCLM_apply, Complex.ofReal_re] using
    h.mapL Complex.reCLM

namespace FourthPairing

/-- Split four labelled sites into two ordered pairs. -/
private def split (π : Equiv.Perm (Fin 4)) :
    (Fin 4 → Site) ≃ (Fin 2 → Site) × (Fin 2 → Site) :=
  (Equiv.piCongrLeft (fun _ : Fin 4 => Site)
    ((finSumFinEquiv (m := 2) (n := 2)).trans π)).symm.trans
    (Equiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => Site))

private theorem split_apply (π : Equiv.Perm (Fin 4)) (z : Fin 4 → Site) :
    split π z = (![z (π 0), z (π 1)], ![z (π 2), z (π 3)]) := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

/-- Absolute convergence allows relabelling even for noncompact tests. -/
theorem hasSum_pair (ha : 0 < a) (f : Fin 4 → RealTest) (π : Equiv.Perm (Fin 4)) :
    HasSum (fun z : Fin 4 → Site =>
      (cutoffSpinCorrelation ν.val p a ![z (π 0), z (π 1)] *
        cutoffSpinCorrelation ν.val p a ![z (π 2), z (π 3)]) *
      ∏ i, f i (latticePoint a (z i)))
      (mixedMoment (probeFieldLaw ν p a) ![f (π 0), f (π 1)] *
        mixedMoment (probeFieldLaw ν p a) ![f (π 2), f (π 3)]) := by
  have h := hasSum_mixedMoment_probeFieldLaw ν p ha ![f (π 0), f (π 1)]
  have k := hasSum_mixedMoment_probeFieldLaw ν p ha ![f (π 2), f (π 3)]
  have hprod := h.mul k (summable_mul_of_summable_norm h.summable.norm k.summable.norm)
  refine ((split π).hasSum_iff.mpr hprod).congr_fun fun z => ?_
  rw [← Equiv.prod_comp π (fun i => f i (latticePoint a (z i)))]
  simp only [Function.comp_apply, split_apply, Fin.prod_univ_four, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end FourthPairing

/-- Summing the lattice fourth deficits gives the field deficit, without
removing the configurations where two or more labels occupy one site. -/
theorem hasSum_fourthDeficit_probeFieldLaw (ha : 0 < a) (f : Fin 4 → RealTest) :
    HasSum (fun z : Fin 4 → Site => cutoffFourthDeficit ν p a z *
      ∏ i, f i (latticePoint a (z i))) (fourthDeficit (probeFieldLaw ν p a) f) := by
  have h₁ := FourthPairing.hasSum_pair ν p ha f (Equiv.refl _)
  have h₂ := FourthPairing.hasSum_pair ν p ha f (Equiv.swap 1 2)
  have h₃ := FourthPairing.hasSum_pair ν p ha f ((Equiv.swap 1 2).trans (Equiv.swap 2 3))
  have h₄ := hasSum_mixedMoment_probeFieldLaw ν p ha f
  have h := ((h₁.add h₂).add h₃).sub h₄
  simpa (disch := decide) only [fourthDeficit, cutoffFourthDeficit, sub_mul, add_mul,
    Equiv.refl_apply, Equiv.trans_apply, Equiv.swap_apply_def,
    ite_eq_left, ite_eq_right, Pi.sub_apply, Pi.add_apply] using h

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
