module

public import StressTensor.IsingIII.TTT.Wick.Scalar.Jet

/-! The scalar two-jet action is linear without any restriction on the
frame. In the port basis each edge pulls back by one action at each end. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick.Scalar

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

/-- Linear action on the value, gradient and ordered second derivatives. -/
def action (D : Frame) : Data →ₗ[ℝ] Data where
  toFun := act D
  map_add' f g := by
    have hg : grad (f + g) = grad f + grad g := rfl
    have hh : hess (f + g) = hess f + hess g := rfl
    funext i
    rcases i with _ | i | ⟨i, j⟩ <;>
      simp only [act, correction, direction, hg, hh, mulVec_add, dotProduct_add,
        transform, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Pi.add_apply] <;> ring
  map_smul' c f := by
    have hg : grad (c • f) = c • grad f := rfl
    have hh : hess (c • f) = c • hess f := rfl
    funext i
    rcases i with _ | i | ⟨i, j⟩ <;>
      simp only [act, correction, direction, hg, hh, mulVec_smul, dotProduct_smul,
        transform, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Pi.smul_apply,
        RingHom.id_apply, smul_eq_mul] <;> ring

theorem action_apply (D : Frame) (f : Data) : action D f = act D f := rfl

/-- Row i, column a of the jet action. -/
def entry (D : Frame) (i a : Port) : ℝ := act D (Pi.single a 1) i

theorem act_sum (D : Frame) (f : Data) (i : Port) :
    act D f i = ∑ a : Port, entry D i a * f a := by
  have he : f = ∑ a : Port, f a • (Pi.single a 1 : Data) := by
    funext b
    simp [Finset.sum_apply, Pi.single_apply]
  have h := congrArg (fun g => action D g i) he
  simpa only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    action_apply, entry, mul_comm] using h

theorem pull_sum (D E : Frame) (L : Port → Port → ℝ) (i j : Port) :
    pull D E L i j = ∑ a : Port, ∑ b : Port, entry D i a * entry E j b * L a b := by
  simp only [pull, act_sum, Finset.mul_sum, mul_assoc]

end StressTensor.IsingIII.TTT.Wick.Scalar
end
