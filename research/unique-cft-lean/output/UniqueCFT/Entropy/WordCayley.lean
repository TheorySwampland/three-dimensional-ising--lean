module

public import UniqueCFT.Entropy.WordClipEstimate
public import UniqueCFT.Entropy.WordUniform
import Mathlib.Tactic.Abel

/-!
# A unitary replacement for a self-adjoint approximation

The graph projection supplies the real and imaginary parts of the Cayley
transform. This construction is internal to every concrete von Neumann
algebra and fixes every self-adjoint unitary exactly.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Double

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : VonNeumannAlgebra H} {a : H →L[ℂ] H}

theorem base_eq (a : H →L[ℂ] H) : base a = 1 - star a * clip a := by
  apply ContinuousLinearMap.ext
  exact fun x => eq_sub_iff_add_eq.mpr (normal a x)

theorem mul_base (a : H →L[ℂ] H) : a * base a = clip a :=
  ContinuousLinearMap.ext fun x => (clip_apply a x).symm

theorem self_commute (ha : star a = a) : clip a * a = a * clip a := by
  apply ContinuousLinearMap.ext
  intro x
  simpa only [ha, mul_apply_eq_comp] using clip_pull a x

theorem base_mem (ha : a ∈ A) : base a ∈ A := by
  rw [base_eq]
  exact sub_mem (one_mem A) (mul_mem (star_mem ha) (clip_mem ha))

theorem base_self (ha : star a = a) : star (base a) = base a := by
  rw [base_eq, ha, star_sub, star_one, star_mul, ← clip_star, ha, self_commute ha]

theorem base_commute (ha : star a = a) : base a * clip a = clip a * base a := by
  rw [base_eq, ha, sub_mul, mul_sub, one_mul, mul_one, ← mul_assoc, self_commute ha]

theorem clip_sq (ha : star a = a) : clip a * clip a + base a * base a = base a := by
  have he : a * clip a + base a = 1 := by rw [base_eq, ha, add_sub_cancel]
  have hr := congrArg (fun x : H →L[ℂ] H => x * base a) he
  rw [add_mul, one_mul, ← self_commute ha, mul_assoc, mul_base] at hr
  exact hr

private theorem circle {r s : H →L[ℂ] H} (hr : star r = r) (hs : star s = s)
    (hc : s*r = r*s) (hn : r*r + s*s = 1) :
    r + Complex.I • s ∈ unitary (H →L[ℂ] H) := by
  apply Unitary.mem_iff.mpr
  constructor <;>
    simp only [star_add, hr, star_smul, hs, Complex.star_def, Complex.conj_I, neg_smul,
      add_mul, mul_add, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, smul_add, smul_neg, smul_smul,
      Complex.I_mul_I, one_smul, neg_neg, hc] <;> rw [← hn] <;> abel

def cayley (a : H →L[ℂ] H) : H →L[ℂ] H :=
  clip a + clip a + Complex.I • (1 - (base a + base a))

theorem cayley_unitary (ha : star a = a) : cayley a ∈ unitary (H →L[ℂ] H) := by
  apply circle
  · rw [star_add, ← clip_star, ha]
  · rw [star_sub, star_one, star_add, base_self ha]
  · simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, base_commute ha]
    abel
  · have he := eq_sub_iff_add_eq.mpr (clip_sq ha)
    simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, he]
    abel

theorem cayley_mem (ha : a ∈ A) : cayley a ∈ A :=
  add_mem (add_mem (clip_mem ha) (clip_mem ha))
    (A.toStarSubalgebra.smul_mem
      (sub_mem (one_mem _) (add_mem (base_mem ha) (base_mem ha))) _)

theorem cayley_fixed (ha : star a = a) (h₂ : a*a = 1) : cayley a = a := by
  have he : base a + base a = 1 := by
    have hb := base_eq a
    rw [ha, ← mul_base, ← mul_assoc, h₂, one_mul] at hb
    exact eq_sub_iff_add_eq.mp hb
  rw [cayley, he, sub_self, smul_zero, add_zero, ← mul_base, ← mul_add, he, mul_one]

end UniqueCFT.Entropy.PulseWord.Algebra.Double
end
