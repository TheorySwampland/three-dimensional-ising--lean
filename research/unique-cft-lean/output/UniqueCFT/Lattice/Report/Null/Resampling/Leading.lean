module

public import UniqueCFT.Lattice.Report.Null.Resampling.Operator
import Mathlib.Tactic.Ring

/-! The reduction of the extended operator on any graded piece is
the scalar operator defined by the residue probabilities. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling.RegularFamily

open QFTModel.Ising3D Instrument TensorProduct Rapid
open scoped Classical TensorProduct

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    {T : Family Y A} (h : RegularFamily T) (B : Base A)

def realMap (h : RegularFamily T) (B : Base A) : ℕ → Module.End ℝ ↥(localized Y) :=
  (h B.residue.toLinearMap).scalar

theorem real_apply (k : ℕ) (f : ↥(localized Y)) (x : Site → Y) :
    (h.realMap B k f).val x =
      ∑ z, B.residue (T k x z) * f.val (overwrite (box k) x z) := rfl

variable [FiniteDimensional ℝ A]

theorem leading (k : ℕ) : B.Small 1 (h.operator k - Rapid.extend A (h.realMap B) k) := by
  intro f
  refine Base.mem_of_coefficients fun l hl => ?_
  have h₀ (a b : A) : l (a*b) = B.residue a * l b := by
    have he : (a-algebraMap ℝ A (B.residue a)) * b ∈ B.ideal^1 := by
      rw [pow_one]
      apply Ideal.mul_mem_right
      change B.residue (a-algebraMap ℝ A (B.residue a)) = 0
      rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_self]
    have ht := hl _ he
    rwa [sub_mul,map_sub,←Algebra.smul_def,map_smul,smul_eq_mul,sub_eq_zero] at ht
  rw [LinearMap.sub_apply,map_sub,Rapid.extend,coefficient_baseChange,sub_eq_zero]
  refine Subtype.ext (funext fun x => ?_)
  rw [←eval_coefficient,eval_operator,map_sum,real_apply]
  exact Finset.sum_congr rfl fun z _ => by rw [h₀,eval_coefficient]

theorem residue_operator (k : ℕ) (f : A ⊗[ℝ] ↥(localized Y)) :
    coefficient B.residue.toLinearMap (h.operator k f) =
      h.realMap B k (coefficient B.residue.toLinearMap f) := by
  refine Subtype.ext (funext fun x => ?_)
  rw [←eval_coefficient,eval_operator,map_sum,real_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [←eval_coefficient]
  exact map_mul B.residue _ _

theorem nested (hq : Nested h.operator) : Nested (h.realMap B) := by
  intro i j hij f
  have he := congrArg (coefficient B.residue.toLinearMap) (hq i j hij (1 ⊗ₜ[ℝ] f))
  simpa only [residue_operator,coefficient_tmul,AlgHom.toLinearMap_apply,map_one,one_smul]
    using he

end UniqueCFT.Report.Null.Resampling.RegularFamily
end
