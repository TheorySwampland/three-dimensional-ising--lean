module

public import StressTensor.IsingIII.TTT.Wick.Axis.Basis
import StressTensor.IsingIII.TTT.BasisKernel.Axis
import StressTensor.IsingIII.TTT.BasisKernel.Linear
import StressTensor.IsingIII.TTT.BasisKernel.Algebra

/-! Expansion of polarized identities from the five axial tests to arbitrary
matrices, with independent linearity in the tensor slots. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick

def component (A : Tensor) : Fin 5 → ℝ :=
  ![(polar A).a, (polar A).x, (polar A).y, (polar A).p, (polar A).q]

theorem project_expand (A : Tensor) :
    project A = ∑ i : Fin 5, component A i • basisTest i := by
  rw [project_eq_st, BasisKernel.st, Polar.expand, Fin.sum_univ_five]
  rfl

/-- A scalar reading depends linearly on the trace-free projection. -/
def Expands (f : Tensor → ℝ) : Prop :=
  ∀ A, f A = ∑ i, component A i * f (basisTest i)

def PairSpan (F : Tensor → Tensor → ℝ) : Prop :=
  (∀ B, Expands (fun A => F A B)) ∧ ∀ A, Expands (F A)

def TripleSpan (F : Tensor → Tensor → Tensor → ℝ) : Prop :=
  (∀ B C, Expands (fun A => F A B C)) ∧
  (∀ A C, Expands (fun B => F A B C)) ∧ ∀ A B, Expands (F A B)

namespace Expands

variable {f g : Tensor → ℝ}

theorem of_linear (L : Tensor →ₗ[ℝ] ℝ) (he : ∀ A, f A = L (project A)) : Expands f := by
  intro A
  rw [he, project_expand, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, he, project_basis]

theorem entry (i j : Index) : Expands (fun A => project A i j) := by
  intro A
  dsimp only
  rw [project_expand, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, project_basis]

theorem add (hf : Expands f) (hg : Expands g) : Expands (fun A => f A + g A) := by
  intro A
  dsimp only
  rw [hf A, hg A]
  simp only [mul_add, Finset.sum_add_distrib]

theorem sub (hf : Expands f) (hg : Expands g) : Expands (fun A => f A - g A) := by
  intro A
  dsimp only
  rw [hf A, hg A]
  simp only [mul_sub, Finset.sum_sub_distrib]

theorem const_mul (c : ℝ) (hf : Expands f) : Expands (fun A => c * f A) := by
  intro A
  dsimp only
  rw [hf A, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem mul_const (hf : Expands f) (c : ℝ) : Expands (fun A => f A * c) := by
  intro A
  dsimp only
  rw [hf A, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _

theorem div_const (hf : Expands f) (c : ℝ) : Expands (fun A => f A / c) := by
  simpa only [div_eq_mul_inv] using hf.mul_const c⁻¹

theorem sum {ι : Type*} [Fintype ι] {F : ι → Tensor → ℝ} (h : ∀ i, Expands (F i)) :
    Expands (fun A => ∑ i, F i A) := by
  intro A
  simp only [fun i => h i A, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem ext (hf : Expands f) (hg : Expands g) (hb : ∀ i, f (basisTest i) = g (basisTest i))
    (A : Tensor) : f A = g A := by
  rw [hf A, hg A]
  simp only [hb]

end Expands

theorem PairSpan.ext {F G : Tensor → Tensor → ℝ} (hF : PairSpan F) (hG : PairSpan G)
    (hb : ∀ i j, F (basisTest i) (basisTest j) = G (basisTest i) (basisTest j)) (A B : Tensor) :
    F A B = G A B :=
  (hF.1 B).ext (hG.1 B) (fun i => (hF.2 _).ext (hG.2 _) (hb i) B) A

theorem TripleSpan.ext {F G : Tensor → Tensor → Tensor → ℝ} (hF : TripleSpan F) (hG : TripleSpan G)
    (hb : ∀ i j k, F (basisTest i) (basisTest j) (basisTest k) =
      G (basisTest i) (basisTest j) (basisTest k)) (A B C : Tensor) : F A B C = G A B C :=
  (hF.1 B C).ext (hG.1 B C)
    (fun i => (hF.2.1 _ C).ext (hG.2.1 _ C)
      (fun j => (hF.2.2 _ _).ext (hG.2.2 _ _) (hb i j) C) B) A

private theorem pair_target_span (c : ℝ) :
    PairSpan (fun A B => c * contract (project A) (transform (inversionMatrix pole) (project B))) := by
  constructor
  · intro B
    apply Expands.const_mul
    unfold contract
    exact Expands.sum fun i => Expands.sum fun j => (Expands.entry i j).mul_const _
  · intro A
    apply Expands.const_mul
    let L : Tensor →ₗ[ℝ] ℝ := {
      toFun B := contract (project A) (transform (inversionMatrix pole) B)
      map_add' B C := by
        simp only [transform_add, TwoPoint.contract_eq_trace, transpose_add,
          Matrix.mul_add, trace_add]
      map_smul' r B := by
        simp only [transform_smul, TwoPoint.contract_eq_trace, transpose_smul,
          Matrix.mul_smul, trace_smul, RingHom.id_apply]
    }
    exact Expands.of_linear L fun _ => rfl

theorem pair_axis_of_basis (F : Two) (h : PairSpan (F 0 pole))
    (he : ∀ i j, F 0 pole (basisTest i) (basisTest j) =
      (3 / (2 * (4 * Real.pi) ^ 2)) *
        contract (basisTest i) (transform (inversionMatrix pole) (basisTest j))) :
    PairAxis F := by
  apply h.ext (pair_target_span _)
  simpa only [project_basis] using he

open BasisKernel in
theorem evaluate_span (p q : ℝ) : TripleSpan (evaluate p q) := by
  have hm (A C : Tensor) : Expands (fun B => evaluate p q A B C) := by
    apply Expands.of_linear (shapeSlot p q (inversionMatrix pole) A C)
    intro B
    rw [shapeSlot_apply, shape_axis, project_eq_st, st, evaluate, evaluate, polar_tensor]
  refine ⟨fun B C => ?_, hm, fun A B => ?_⟩
  · have he (A : Tensor) : evaluate p q A B C = evaluate p q B A C := by
      rw [← shape_axis, ← shape_axis, shape_swap₁₂]
    simp only [he]
    exact hm B C
  · have he (C : Tensor) : evaluate p q A B C = evaluate p q A C B := by
      rw [← shape_axis, ← shape_axis, shape_swap₂₃]
    change Expands (fun C => evaluate p q A B C)
    simp only [he]
    exact hm A B

theorem triple_axis_of_basis (F : Three) (p q : ℝ) (h : TripleSpan (F (-pole) 0 pole))
    (he : ∀ i j k, 8 * (4 * Real.pi) ^ 3 *
      F (-pole) 0 pole (basisTest i) (basisTest j) (basisTest k) =
      evaluate p q (basisTest i) (basisTest j) (basisTest k)) :
    TripleAxis F p q := by
  have hF : TripleSpan (fun A B C => 8 * (4 * Real.pi) ^ 3 * F (-pole) 0 pole A B C) :=
    ⟨fun B C => (h.1 B C).const_mul _, fun A C => (h.2.1 A C).const_mul _,
      fun A B => (h.2.2 A B).const_mul _⟩
  exact hF.ext (evaluate_span p q) he

end StressTensor.IsingIII.TTT.Wick
end
