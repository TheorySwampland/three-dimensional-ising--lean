module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Polynomial.Coefficient

/-! Polynomial multiplication of a single real letter in a compact test
tensor, leaving every other letter unchanged. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Polynomial

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open StressTensor.IsingIII.OPE.Buffered.Tube
open scoped Topology

namespace Factor

variable {n : ℕ}

/-- Multiply the test at one specified slot. -/
def insert (p : Factor) (i : Fin n) (f : Fin n → RealTest) : Fin n → RealTest :=
  Function.update f i (p.weight (f i))

theorem insert_compact (p : Factor) (i : Fin n) {f : Fin n → RealTest}
    (hf : ∀ j, HasCompactSupport ⇑(f j)) (j : Fin n) :
    HasCompactSupport ⇑(p.insert i f j) := by
  by_cases h : j = i
  · subst j
    rw [insert, Function.update_self]
    exact p.compact (hf i)
  rw [insert, Function.update_of_ne h]
  exact hf j

theorem insert_tensor (p : Factor) (i : Fin n) (f : Fin n → RealTest) (x : Config 2 n) :
    (∏ j, (p.insert i f j (x j) : ℂ)) =
      (p.real (x i) : ℂ) * ∏ j, (f j (x j) : ℂ) := by
  have he : (∏ j ∈ Finset.univ.erase i, (p.insert i f j (x j) : ℂ)) =
      ∏ j ∈ Finset.univ.erase i, (f j (x j) : ℂ) :=
    Finset.prod_congr rfl fun j hj => by
      rw [insert, Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), he,
    ← Finset.prod_erase_mul Finset.univ (fun j => (f j (x j) : ℂ)) (Finset.mem_univ i),
    insert, Function.update_self, weight_apply, Complex.ofReal_mul, mul_left_comm]

theorem insert_mul (p q : Factor) (i : Fin n) (f : Fin n → RealTest) :
    (p.mul q).insert i f = q.insert i (p.insert i f) := by
  simp only [insert, Function.update_self, Function.update_idem]
  congr 1
  apply SchwartzMap.ext
  intro x
  simp only [weight_apply, real, Pi.mul_apply, mul_assoc, mul_left_comm]

end Factor
end StressTensor.IsingIII.WardCharge.Observable.Local.Polynomial
end
