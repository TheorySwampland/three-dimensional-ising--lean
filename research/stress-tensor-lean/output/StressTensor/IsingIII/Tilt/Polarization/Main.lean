module

public import StressTensor.IsingIII.Tilt.Polarization.Wick
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.OperatorProduct.Definition
import Mathlib.Tactic.Ring

/-! Pass from a component identity to the physical polarized kernel.
The finite background coefficients are the same for every choice of
the two distinguished tensor indices. -/

@[expose] public section
namespace StressTensor.IsingIII.Tilt

open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (JointField)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (SeparatedKernel wickFactor)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.OperatorProduct
  (polarized)

#check @polarized
#check @wick_rotation
#check @Finset.sum_comm
#check @Finset.mul_sum

theorem polarized_of_components {Λ ι : Type*} [Fintype ι] {n : ℕ}
    {K : SeparatedKernel Λ} {τ : JointField.TensorLabel 2 Λ}
    {l : Fin n → Λ} {x : Config 2 n} {p : Point 2} {v : Circle} {t : ℝ}
    {k : ι → Fin n → Λ} {c : ι → ℂ}
    (h : ∀ i j, K (n+1) (Fin.cons (τ i j) l) (Fin.cons p x) =
      ∑ r, ∑ s, (path v ((t : ℂ) * Complex.I) r i * path v ((t : ℂ) * Complex.I) s j) *
        ∑ a, c a * K (n+1) (Fin.cons (τ r s) (k a))
          (Fin.cons (rotate v t p) (rotate v t ∘ x))) (e : Point 2) :
    polarized K τ l x p e =
      ∑ a, c a * polarized K τ (k a) (rotate v t ∘ x) (rotate v t p) (rotate v t e) := by
  let G (a : ι) (r s : Fin 3) := K (n+1) (Fin.cons (τ r s) (k a))
    (Fin.cons (rotate v t p) (rotate v t ∘ x))
  change (∑ i, ∑ j, ((e i * e j : ℝ) : ℂ) * ((wickFactor i j)⁻¹ *
    K (n+1) (Fin.cons (τ i j) l) (Fin.cons p x))) =
      ∑ a, c a * ∑ r, ∑ s, ((rotate v t e r * rotate v t e s : ℝ) : ℂ) *
        ((wickFactor r s)⁻¹ * G a r s)
  have hw := wick_rotation v t e (fun r s => ∑ a, c a * G a r s)
  refine Eq.trans ?_ (hw.trans ?_)
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (fun z : ℂ => ((e i * e j : ℝ) : ℂ) * ((wickFactor i j)⁻¹ * z)) (h i j)
  simp only [Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
  ring

set_option pp.proofs true in
#check @polarized_of_components
#print axioms polarized_of_components

end StressTensor.IsingIII.Tilt
