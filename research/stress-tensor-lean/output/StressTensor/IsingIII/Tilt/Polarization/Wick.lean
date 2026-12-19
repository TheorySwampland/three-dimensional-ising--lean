module

public import StressTensor.IsingIII.Tilt.Boost.Main
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Definition.Extension
import StressTensor.IsingIII.RealTime.Candidate.Rotation
import Mathlib.Tactic.Ring

/-! The inverse Wick factor supplies one phase on each covariant
index. The continued boost therefore rotates the real polarization
by the same angle as the point configuration. -/

@[expose] public section
namespace StressTensor.IsingIII.Tilt

open QFTInfra.Foundation
open QFTInfra.WickRotationReconstruction (wickRotate)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime (wickFactor)
open RealTime.Candidate (b b_phase wick_entry)

#check @b_phase
#check @wick_entry
#check @wickFactor
#check @path_wick
#check @eq_inv_of_mul_eq_one_left
#check @Fintype.sum_prod_type
#check @Finset.sum_mul_sum

theorem inverse_wickFactor (i j : Fin 3) : (wickFactor i j)⁻¹ = b i * b j := by
  have h : (b i * b j) * wickFactor i j = 1 := b_phase i j
  exact (eq_inv_of_mul_eq_one_left h).symm

theorem wick_polarization (v : Circle) (t : ℝ) (e : Point 2) (r : Fin 3) :
    (∑ i, path v ((t : ℂ) * Complex.I) r i * (b i * (e i : ℂ))) =
      b r * (rotate v t e r : ℂ) := by
  let X : Config 2 1 := fun _ => e
  have h := congrFun (congrFun (path_wick v t X) (0 : Fin 1)) r
  change (∑ i, path v ((t : ℂ) * Complex.I) r i * wickRotate X 0 i) =
    wickRotate (rotate v t ∘ X) 0 r at h
  simpa only [wick_entry, Function.comp_apply, X] using h

private theorem exchange_pairs (F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ) :
    (∑ i, ∑ j, ∑ r, ∑ s, F i j r s) = ∑ r, ∑ s, ∑ i, ∑ j, F i j r s := by
  have h : (∑ a : Fin 3 × Fin 3, ∑ c : Fin 3 × Fin 3, F a.1 a.2 c.1 c.2) =
      ∑ c : Fin 3 × Fin 3, ∑ a : Fin 3 × Fin 3, F a.1 a.2 c.1 c.2 := Finset.sum_comm
  simpa only [Fintype.sum_prod_type] using h

/-- The identity holds for an arbitrary complex matrix of background
readings, with no symmetry condition on that matrix. -/
theorem wick_rotation (v : Circle) (t : ℝ) (e : Point 2) (G : Fin 3 → Fin 3 → ℂ) :
    (∑ i, ∑ j, ((e i * e j : ℝ) : ℂ) * ((wickFactor i j)⁻¹ *
      ∑ r, ∑ s, (path v ((t : ℂ) * Complex.I) r i *
        path v ((t : ℂ) * Complex.I) s j) * G r s)) =
      ∑ r, ∑ s, ((rotate v t e r * rotate v t e s : ℝ) : ℂ) *
        ((wickFactor r s)⁻¹ * G r s) := by
  simp only [Complex.ofReal_mul, inverse_wickFactor, Finset.mul_sum]
  rw [exchange_pairs]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  trans (∑ i, path v ((t : ℂ) * Complex.I) r i * (b i * (e i : ℂ))) *
    (∑ j, path v ((t : ℂ) * Complex.I) s j * (b j * (e j : ℂ))) * G r s
  · rw [Finset.sum_mul_sum]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [wick_polarization, wick_polarization]
  ring

#check @inverse_wickFactor
#check @wick_polarization
#check @wick_rotation
#print axioms inverse_wickFactor
#print axioms wick_polarization
#print axioms wick_rotation

end StressTensor.IsingIII.Tilt
