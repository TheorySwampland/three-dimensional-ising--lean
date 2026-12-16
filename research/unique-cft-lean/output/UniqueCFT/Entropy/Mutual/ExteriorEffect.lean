module

public import UniqueCFT.Entropy.Mutual.ExteriorBlock
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! A contraction is a complex linear combination of four effects.
The imaginary terms detect the skew-symmetric part of a real block. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual.Remote

open Matrix Complex
open scoped ComplexOrder

variable {B : Type*} [Fintype B] [DecidableEq B] {X : Matrix B B ℂ}

def Effect (T : Matrix B B ℂ) : Prop := T.PosSemidef ∧ (1 - T).PosSemidef

def effect (X : Matrix B B ℂ) : Matrix B B ℂ :=
  (1 / 4 : ℝ) • ((1 + X)ᴴ * (1 + X))

theorem Contractive.neg (h : Contractive X) : Contractive (-X) := by
  simpa only [Contractive, conjTranspose_neg, neg_mul_neg] using h

theorem Contractive.imaginary (h : Contractive X) : Contractive (I • X) := by
  unfold Contractive
  rw [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
    Complex.star_def, conj_I, neg_mul, I_mul_I, neg_neg, one_smul]
  exact h

theorem Contractive.effect (h : Contractive X) : Effect (effect X) := by
  refine ⟨(posSemidef_conjTranspose_mul_self _).smul (by norm_num : (0 : ℝ) ≤ 1 / 4), ?_⟩
  have he : 1 - Remote.effect X = (1 / 4 : ℝ) • ((1 - X)ᴴ * (1 - X)) +
      (1 / 2 : ℝ) • (1 - Xᴴ * X) := by
    simp only [Remote.effect, conjTranspose_add, conjTranspose_one, conjTranspose_sub,
      add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one]
    ext a b
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, real_smul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  rw [he]
  exact ((posSemidef_conjTranspose_mul_self _).smul (by norm_num : (0 : ℝ) ≤ 1 / 4)).add
    (Matrix.PosSemidef.smul h (by norm_num : (0 : ℝ) ≤ 1 / 2))

private theorem polarization (X : Matrix B B ℂ) :
    effect X - effect (-X) = (1 / 2 : ℂ) • (X + Xᴴ) := by
  simp only [effect, conjTranspose_add, conjTranspose_one, conjTranspose_neg, add_mul, mul_add,
    one_mul, mul_one, neg_mul, mul_neg]
  ext a b
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, smul_eq_mul]
  ring

theorem reconstruct (X : Matrix B B ℂ) :
    effect X - effect (-X) - I • (effect (I • X) - effect (-(I • X))) = X := by
  rw [polarization, polarization, conjTranspose_smul, Complex.star_def, conj_I]
  ext a b
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (-(X a b - Xᴴ a b) / 2) * I_sq

end UniqueCFT.Entropy.Mutual.Remote
end
