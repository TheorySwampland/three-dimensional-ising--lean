module

public import StressTensor.IsingIII.Tilt.Channel.Basic
public import StressTensor.IsingIII.Tilt.Standard.Action
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Prefix a scalar or a tensor without changing any of the channels
already chosen for the background word. The background may be empty
and any of its slots may have zero components. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Tilt

open QFTInfra.WightmanAxiom (JointField)

#check @evaluate
#check @Fin.consEquiv
#check @tensorSlot_pair
#check @tensorCoefficient_pair
#check @tensorCoefficient_diff
#check @scalar_transforms
#check @tensor_transforms

variable {Λ : Type*} {n : ℕ}

private theorem evaluate_head (q : Fin (n+1) → Channel Λ) (z : ℂ) (f : (Fin (n+1) → Λ) → ℂ) :
    evaluate q z f = ∑ b, (q 0).d b z *
      evaluate (fun i : Fin n => q i.succ) z (fun k => f (Fin.cons ((q 0).k b) k)) := by
  unfold evaluate
  rw [← Equiv.sum_comp (Fin.consEquiv (fun i : Fin (n+1) => Fin (q i).m)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc]
  refine congrArg (_ * ·) (congrArg (_ * ·) (congrArg f ?_))
  funext i
  cases i using Fin.cases <;> rfl

theorem evaluate_cons (c : Channel Λ) (s : Fin n → Channel Λ) (z : ℂ)
    (f : (Fin (n+1) → Λ) → ℂ) :
    evaluate (Fin.cons c s) z f =
      ∑ b, c.d b z * evaluate s z (fun k => f (Fin.cons (c.k b) k)) :=
  evaluate_head (Fin.cons c s) z f

def scalarChannel (σ : Λ) : Channel Λ :=
  ⟨1, fun _ => σ, fun _ _ => 1, fun _ => analyticAt_const⟩

def tensorChannel (τ : JointField.TensorLabel 2 Λ) (v : Circle) (i j : Fin 3) : Channel Λ :=
  ⟨3*3, tensorSlot τ, tensorCoefficient v i j,
    fun b => (tensorCoefficient_diff v i j b).analyticAt 0⟩

theorem evaluate_scalar (σ : Λ) (s : Fin n → Channel Λ) (z : ℂ) (f : (Fin (n+1) → Λ) → ℂ) :
    evaluate (Fin.cons (scalarChannel σ) s) z f =
      evaluate s z (fun k => f (Fin.cons σ k)) := by
  rw [evaluate_cons]
  change (∑ _ : Fin 1, (1 : ℂ) * evaluate s z (fun k => f (Fin.cons σ k))) = _
  rw [Fin.sum_univ_one, one_mul]

theorem evaluate_tensor (τ : JointField.TensorLabel 2 Λ) (v : Circle) (i j : Fin 3)
    (s : Fin n → Channel Λ) (z : ℂ) (f : (Fin (n+1) → Λ) → ℂ) :
    evaluate (Fin.cons (tensorChannel τ v i j) s) z f =
      ∑ r, ∑ a, (path v z r i * path v z a j) *
        evaluate s z (fun k => f (Fin.cons (τ r a) k)) := by
  rw [evaluate_cons]
  change (∑ b : Fin (3*3), tensorCoefficient v i j b z *
    evaluate s z (fun k => f (Fin.cons (tensorSlot τ b) k))) = _
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [tensorSlot_pair, tensorCoefficient_pair]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : JointField 2 H Λ} {V : H ≃ₗᵢ[ℂ] H} {v : Circle} {t : ℝ}
    {σ : Λ} {τ : JointField.TensorLabel 2 Λ}

theorem scalarChannel_transforms (h : J.TransformsScalar V (L v t) σ) :
    Transforms J V (L v t) σ (scalarChannel σ).k (fun b => (scalarChannel σ).d b t) :=
  scalar_transforms h

theorem tensorChannel_transforms (h : J.TransformsTensor V (L v t) τ) (i j : Fin 3) :
    Transforms J V (L v t) (τ i j) (tensorChannel τ v i j).k
      (fun b => (tensorChannel τ v i j).d b t) :=
  tensor_transforms h i j

end StressTensor.IsingIII.Tilt
end

open StressTensor.IsingIII.Tilt
set_option pp.proofs true

#check @evaluate_cons
#check @scalarChannel
#check @tensorChannel
#check @evaluate_scalar
#check @evaluate_tensor
#check @scalarChannel_transforms
#check @tensorChannel_transforms

#print axioms evaluate_cons
#print axioms scalarChannel
#print axioms tensorChannel
#print axioms evaluate_scalar
#print axioms evaluate_tensor
#print axioms scalarChannel_transforms
#print axioms tensorChannel_transforms
