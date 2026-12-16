module

public import UniqueCFT.Entropy.WordFactor
import Mathlib.Data.Matrix.Basis

/-!
# Removing a finite matrix factor

Matrix units give an explicit decomposition into coefficients in the
relative commutant. This proves both reconstruction of the larger algebra
and relative closure over a commuting finite factor.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F X P : VonNeumannAlgebra H} {n : ℕ}

abbrev Chart (F : VonNeumannAlgebra H) (n : ℕ) :=
  Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] F.toStarSubalgebra

namespace Chart

variable (e : Chart F n)

/-- The unital representation on the ambient space. -/
def rep : Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  F.toStarSubalgebra.subtype.comp e.toStarAlgHom

def unit (i j : Fin n) : H →L[ℂ] H := e.rep (Matrix.single i j 1)

theorem unit_mem (i j : Fin n) : e.unit i j ∈ F := (e _).property

theorem unit_mul (i j k l : Fin n) :
    e.unit i j * e.unit k l = if j = k then e.unit i l else 0 := by
  unfold unit
  rw [← map_mul]
  by_cases h : j = k
  · subst k
    rw [Matrix.single_mul_single_same, one_mul, ite_eq_left rfl]
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ h, map_zero, ite_eq_right h]

theorem sum_diag : ∑ i, e.unit i i = 1 := by
  simp only [unit, ← map_sum, Matrix.sum_single_one, map_one]

/-- Extract the matrix coefficient indexed by `i,j`, repeated on the
diagonal of the finite factor. -/
def coefficient (x : H →L[ℂ] H) (i j : Fin n) : H →L[ℂ] H :=
  ∑ k, e.unit k i * x * e.unit j k

theorem unit_coefficient (x : H →L[ℂ] H) (a b i j : Fin n) :
    e.unit a b * e.coefficient x i j = e.unit a i * x * e.unit j b := by
  unfold coefficient
  rw [Finset.mul_sum, Finset.sum_eq_single b]
  · rw [← mul_assoc, ← mul_assoc, e.unit_mul, ite_eq_left rfl]
  · intro k _ hk
    rw [← mul_assoc, ← mul_assoc, e.unit_mul, ite_eq_right hk.symm, zero_mul, zero_mul]
  · simp

theorem coefficient_unit (x : H →L[ℂ] H) (a b i j : Fin n) :
    e.coefficient x i j * e.unit a b = e.unit a i * x * e.unit j b := by
  unfold coefficient
  rw [Finset.sum_mul, Finset.sum_eq_single a]
  · rw [mul_assoc, e.unit_mul, ite_eq_left rfl]
  · intro k _ hk
    rw [mul_assoc, e.unit_mul, ite_eq_right hk, mul_zero]
  · simp

theorem mem_commutant_of_units {x : H →L[ℂ] H}
    (h : ∀ i j, e.unit i j * x = x * e.unit i j) : x ∈ F.commutant := by
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro y hy
  obtain ⟨a, ha⟩ := e.surjective ⟨y, hy⟩
  have he : e.rep a = y := congrArg (fun t : F.toStarSubalgebra => t.val) ha
  rw [← he, Matrix.matrix_eq_sum_single a, map_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hs : Matrix.single i j (a i j) = a i j • Matrix.single i j (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul, smul_mul_assoc, mul_smul_comm]
  exact congrArg (fun z => a i j • z) (h i j)

theorem coefficient_commutes (x : H →L[ℂ] H) (i j : Fin n) :
    e.coefficient x i j ∈ F.commutant :=
  e.mem_commutant_of_units fun a b =>
    (e.unit_coefficient x a b i j).trans (e.coefficient_unit x a b i j).symm

theorem coefficient_mem (h : F ≤ X) {x : H →L[ℂ] H} (hx : x ∈ X) (i j : Fin n) :
    e.coefficient x i j ∈ meet X F.commutant :=
  ⟨sum_mem fun k _ => mul_mem (mul_mem (h (e.unit_mem k i)) hx) (h (e.unit_mem j k)),
    e.coefficient_commutes x i j⟩

theorem reconstruct (x : H →L[ℂ] H) :
    ∑ i, ∑ j, e.unit i j * e.coefficient x i j = x := by
  simp only [e.unit_coefficient, ← Finset.mul_sum, e.sum_diag, mul_one, ← Finset.sum_mul,
    one_mul]

include e in
theorem join_relative (h : F ≤ X) : join (meet X F.commutant) F = X := by
  refine le_antisymm (join_le.mpr ⟨(le_meet.mp le_rfl).1, h⟩) ?_
  intro x hx
  rw [← e.reconstruct x]
  exact sum_mem fun i _ => sum_mem fun j _ =>
    mul_mem (le_join_right _ _ (e.unit_mem i j)) (le_join_left _ _ (e.coefficient_mem h hx i j))

end Chart

theorem Factor.join_relative (hf : Factor F) (h : F ≤ X) :
    join (meet X F.commutant) F = X := by
  obtain ⟨n, _, ⟨e⟩⟩ := hf
  exact Chart.join_relative e h

theorem Factor.closedOver (hf : Factor F) (hp : Apart P F) : ClosedOver P F := by
  rw [ClosedOver, ← cap_cap]
  unfold cap
  rw [commutant_join P F, hf.join_relative hp.symm, VonNeumannAlgebra.commutant_commutant]

end UniqueCFT.Entropy.PulseWord.Algebra
end
