module

public import UniqueCFT.Lattice.Strip.Window.Interior.Reality
public import UniqueCFT.Entropy.WordTrial

/-! A complex test is a finite sum of products of real coordinates.
The product-state vector uses the adjoints and conjugate coefficients. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior.RealForm

open Entropy.PulseWord.Algebra ContinuousLinearMap
open scoped TensorProduct ComplexConjugate

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace E] [CompleteSpace H]
    (F : RealForm E H) {A B : VonNeumannAlgebra H}

def factor : Bool → ℂ
  | true => 1
  | false => Complex.I

def coord (T : H →L[ℂ] H) : Bool → (E →L[ℝ] E)
  | true => F.re T
  | false => F.im T

omit [CompleteSpace E] [CompleteSpace H] in
theorem action (T : H →L[ℂ] H) (v : E) :
    T (F.lift v) = ∑ i, factor i • F.lift (F.coord T i v) := by
  rw [Fintype.sum_bool, F.act T v]
  simp only [factor,coord,one_smul]

theorem action_star (T : H →L[ℂ] H) (v : E) :
    star T (F.lift v) = ∑ i, conj (factor i) • F.lift (adjoint (F.coord T i) v) := by
  rw [Fintype.sum_bool, F.act_star T v]
  simp only [factor,coord,map_one,one_smul]

abbrev Index (u : Trial A B) := Fin u.n × Bool × Bool

def coeff (u : Trial A B) (i : Index u) := factor i.2.1 * factor i.2.2

def left (u : Trial A B) (i : Index u) := F.coord (u.left i.1) i.2.1

def right (u : Trial A B) (i : Index u) := F.coord (u.right i.1) i.2.2

omit [CompleteSpace E] in
theorem joint (u : Trial A B) (v : E) :
    u.joint (F.lift v) = ∑ i : Index u, coeff u i • F.lift (F.left u i (F.right u i v)) := by
  rw [Trial.joint, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [F.action (u.right i), map_sum, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, F.action (u.left i), Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_smul, mul_comm]
  rfl

theorem reference (u : Trial A B) (v : E) :
    u.reference (F.lift v) = ∑ i : Index u, conj (coeff u i) •
      (F.lift (adjoint (F.left u i) v) ⊗ₜ[ℂ] F.lift (adjoint (F.right u i) v)) := by
  rw [Trial.reference, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [F.action_star, F.action_star, Fintype.sum_prod_type, TensorProduct.sum_tmul]
  simp only [TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul, coeff, map_mul, left, right]

end UniqueCFT.StripWindow.Interior.RealForm
end
