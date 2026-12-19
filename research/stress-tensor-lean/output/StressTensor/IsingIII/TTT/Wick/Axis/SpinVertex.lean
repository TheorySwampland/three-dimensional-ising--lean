module

public import StressTensor.IsingIII.TTT.Wick.Axis.SpinInteger
public import StressTensor.IsingIII.TTT.Wick.Spin.Definition
public import StressTensor.IsingIII.TTT.Wick.Axial

/-! Sparse expansion of a spinor vertex with a common denominator.
Keeping the derivative signs explicit allows us to use the independent
endpoint derivatives in the public propagator. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick

/-- Departure differentiations enter positively. Arrival differentiations
are subtracted at the vertex and will cancel the sign in the edge. -/
def legSign (m : Bool) : ℝ := if m then 1 else -1

private theorem scalar_fold (s : List Entry) (r D : ℝ)
    (f : Index → Index → ℝ) (g : Entry → Bool → ℤ)
    (h : ∀ e : Entry, r * f e.1 e.2.1 = ((g e true + g e false : ℤ) : ℝ) / D) :
    r * (s.map fun e => (e.2.2 : ℝ) / 2 * (f e.1 e.2.1 / 2)).sum =
      ((s.map fun e => e.2.2 * (g e true + g e false)).sum : ℤ) / (4 * D) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, mul_add, ih,
      Int.cast_add, Int.cast_mul, add_div]
    congr 1
    rw [show r * ((a.2.2 : ℝ) / 2 * (f a.1 a.2.1 / 2)) =
        (a.2.2 : ℝ) * (r * f a.1 a.2.1) / 4 by ring, h]
    ring

/-- A vertex on a basis polarization contributes an integer coefficient
and the common inverse factor four. The preceding signed factors are
accumulated in r. -/
theorem spinVertex_fold (i : Fin 5) (f : SpinMatrix → Word → Word → ℝ)
    (r D : ℝ) (g : Entry → Bool → ℤ)
    (h : ∀ (e : Entry) (m : Bool),
      r * legSign m * f (pauli e.1) (fermionOut e.2.1 m) (fermionIn e.2.1 m) =
        (g e m : ℝ) / D) :
    r * spinVertex (basisTest i) f = (intSpinFold i g : ℝ) / (4 * D) := by
  let F (j k : Index) := f (pauli j) [k] [] - f (pauli j) [] [k]
  have he : spinVertex (basisTest i) f = ∑ j, ∑ k, project (basisTest i) j k * (F j k / 2) := by
    simp only [spinVertex, slash_eq, pauli, F, div_mul_eq_mul_div, mul_div_assoc]
  rw [he, basis_fold, intSpinFold]
  apply scalar_fold
  intro e
  have h₁ := h e true
  have h₂ := h e false
  simp only [legSign, fermionOut, fermionIn, Bool.false_eq_true, ite_true, ite_false,
    mul_one, mul_neg_one] at h₁ h₂
  unfold F
  rw [Int.cast_add, add_div, ← h₁, ← h₂]
  ring

end StressTensor.IsingIII.TTT.Wick
end
