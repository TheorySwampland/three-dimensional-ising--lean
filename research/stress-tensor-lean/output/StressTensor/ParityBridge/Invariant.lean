module

public import StressTensor.ParityBridge.WindowTurn
public import StressTensor.Cone.Character

/-! The orbit sum is invariant under spin reversal and each of the
two coordinate mirrors. This is pointwise and requires no assumptions
on the weight or the measure. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Radial UniqueCFT.Coupling StressTensor.Separation
open StressTensor.Orbit (Seed bump smooth smoothSum)

variable (r : Seed) (t : ℝ) (ht : 0 < t) (d : Fin 4) (R : ℝ) (f : Point 2 → ℝ)

theorem smoothSum_flip (ω : TemperedField) :
    smoothSum r t ht d R f (-ω) = smoothSum r t ht d R f ω := by
  simp only [smoothSum, smooth, neg_apply, neg_mul_neg]

theorem smoothSum_reflect {v : Point 2} {b : Fin 4}
    (hb : ∀ x, (mirror v).motion x = act b x) (ω : TemperedField) :
    smoothSum r t ht d R f ((mirror v).sample ω) = smoothSum r t ht d R f ω := by
  have ha (g : Fin 4) (x : Point 2) :
      (mirror v).sample ω (bump r t ht (act g x)) = ω (bump r t ht (act (op g b) x)) := by
    rw [Rigid.sample_apply, bump_pull, hb, ← act_op, op_comm b g]
  unfold smoothSum
  refine Fintype.sum_equiv (Separation.shift b) _ _ fun g => ?_
  have he : op (op g d) b = op (op g b) d := by rw [op_assoc, op_comm d b, ← op_assoc]
  simp only [smooth, ha, Separation.shift_apply, he]

theorem smoothSum_invariant (μ : FieldLaw) (r : Seed) (t : ℝ) (ht : 0 < t)
    (d : Fin 4) (R : ℝ) (f : Point 2 → ℝ) :
    Invariant μ (smoothSum r t ht d R f) := by
  refine ⟨.of_forall (smoothSum_flip r t ht d R f),
    .of_forall (smoothSum_reflect r t ht d R f (b := 1) ?_),
    .of_forall (smoothSum_reflect r t ht d R f (b := 2) ?_)⟩
  · intro x
    funext i
    norm_num [mirror_axis, act]
  · intro x
    funext i
    norm_num [mirror_axis, act]

end StressTensor.Cone
end
