module

public import StressTensor.IsingIII.TTT.Wick.Axis.ScalarSum
public import StressTensor.IsingIII.TTT.Wick.Axial

/-! Normalization of sparse scalar vertices and signed edges. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick

/-- Each vertex consumes only words of length at most two. Its full
scalar value is obtained from the sparse integer fold by dividing by
sixteen in addition to the common denominator of its inputs. -/
theorem scalarVertex_sparse (i : Fin 5) {D : ℝ}
    {f : Word → Word → ℝ} {g : Word → Word → ℤ}
    (h : ∀ a b : Word, a.length ≤ 2 → b.length ≤ 2 → f a b = (g a b : ℝ) / D) :
    scalarVertex (basisTest i) f = (scalarSparse i g : ℝ) / (16 * D) := by
  rw [scalarVertex, basis_fold i (fun j k =>
    3 / 4 * f [j] [k] - (f [j, k] [] + f [] [j, k]) / 8), scalarSparse]
  induction entries i with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div _ _ (16 * D)]
    rw [ih, h [e.1] [e.2.1] (by simp) (by simp), h [e.1,e.2.1] [] (by simp) (by simp),
      h [] [e.1,e.2.1] (by simp) (by simp)]
    push_cast
    ring

/-- Every occurrence of an edge uses the same factor of 32 and the
inverse area of the unit sphere. -/
theorem scalarLink_eq {s : ℤ} {x y : Point 2} (hs : IsStep s)
    (he : x - y = (s : ℝ) • pole) (a b : Word) (ha : a.length ≤ 2) (hb : b.length ≤ 2) :
    edge scalarProp x y a b = (scalarLink s a b : ℝ) / (32 * (4 * Real.pi)) := by
  have hxy : x ≠ y := sub_ne_zero.mp (by rw [he]; exact step_ne hs)
  have hw : (a ++ b).length ≤ 4 := by rw [List.length_append]; omega
  rw [edge_eq, scalarProp_eq, endpoint_scalar hxy, he, jet_edge hs hw, scalarLink,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  ring

end StressTensor.IsingIII.TTT.Wick
end
