module

public import UniqueCFT.Analysis.Rigidity.Velocity.Project
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Switching between two admissible updates. The loss is the
change of the cutoff times the displacement at one endpoint, so
a displacement bound is needed only on the active region. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y u v u' v' : E} {L M m a b δ C D : ℝ}

def interpolate (t : ℝ) (u v : E) : E := (1-t) • u + t • v

@[simp] theorem interpolate_zero (u v : E) : interpolate 0 u v = u := by simp [interpolate]
@[simp] theorem interpolate_one (u v : E) : interpolate 1 u v = v := by simp [interpolate]

theorem Increment.weaken (h : Increment L m x y u v) (hd : 0 ≤ δ) :
    Increment L (m-δ) x y u v :=
  le_trans h (mul_le_mul_of_nonneg_right (by linarith only [hd]) (norm_nonneg _))

theorem Increment.combine (h : Increment L m x y u v) (g : Increment L m x y u' v')
    (ha : a ∈ Icc (0:ℝ) 1) :
    Increment L m x y (interpolate a u u') (interpolate a v v') := by
  unfold Increment
  rw [show Velocity.interpolate a v v' - Velocity.interpolate a u u' - L • (y-x) =
    (1-a) • (v-u-L • (y-x)) + a • (v'-u'-L • (y-x)) by unfold Velocity.interpolate; module]
  apply (norm_add_le _ _).trans
  rw [norm_smul_of_nonneg (sub_nonneg.mpr ha.2),norm_smul_of_nonneg ha.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ha.2))
    (mul_le_mul_of_nonneg_left g ha.1)).trans_eq (by ring)

theorem Increment.switch (h : Increment L m x y u v) (g : Increment L m x y u' v')
    (ha : a ∈ Icc (0:ℝ) 1) (he : |b-a| * ‖v'-v‖ ≤ δ*‖y-x‖) :
    Increment L (m-δ) x y (interpolate a u u') (interpolate b v v') := by
  unfold Increment
  rw [show interpolate b v v' - interpolate a u u' - L • (y-x) =
    (interpolate a v v' - interpolate a u u' - L • (y-x)) + (b-a) • (v'-v) by unfold interpolate; module]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  exact (add_le_add (h.combine g ha) he).trans_eq (by ring)

namespace Body

variable (B : Body E)

def patch (L : ℝ) (t : ℝ) (x u : E) : E := interpolate t u (B.adjust L x u)

@[simp] theorem patch_zero (L : ℝ) (x u : E) : B.patch L 0 x u = u := interpolate_zero _ _

@[simp] theorem patch_one (L : ℝ) (x u : E) : B.patch L 1 x u = B.adjust L x u := interpolate_one _ _

theorem patch_fixed (t : ℝ) (h : u-L • x ∈ B.carrier) : B.patch L t x u = u := by
  rw [patch,B.adjust_fixed h,interpolate]
  module

theorem patch_gap (L t : ℝ) (x u : E) :
    ‖B.patch L t x u - u‖ = |t| * ‖B.adjust L x u-u‖ := by
  rw [show B.patch L t x u - u = t • (B.adjust L x u-u) by unfold patch interpolate; module,
    norm_smul,Real.norm_eq_abs]

theorem patch_increment (h : Increment L m x y u v) (hl : L ≤ M)
    (ha : a ∈ Icc (0:ℝ) 1) (he : |b-a| * ‖B.adjust M y v-v‖ ≤ δ*‖y-x‖) :
    Increment M (m-δ) x y (B.patch M a x u) (B.patch M b y v) :=
  (h.raise hl).switch (B.adjust_increment h hl) ha he

theorem patch_local (h : Increment L m x y u v) (hl : L ≤ M)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hs : |b-a| ≤ C*‖y-x‖)
    (hx : 0 < a → ‖B.adjust M x u-u‖ ≤ D)
    (hy : 0 < b → ‖B.adjust M y v-v‖ ≤ D) :
    Increment M (m-C*D) x y (B.patch M a x u) (B.patch M b y v) := by
  rcases hb.1.eq_or_lt with he | he
  · rcases ha.1.eq_or_lt with hf | hf
    · rw [← he,← hf,patch_zero,patch_zero]
      exact (h.raise hl).weaken (mul_nonneg hC hD)
    apply Increment.swap
    apply B.patch_increment h.swap hl hb
    rw [abs_sub_comm,norm_sub_rev x y,mul_right_comm C D]
    exact mul_le_mul hs (hx hf) (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))
  apply B.patch_increment h hl ha
  rw [mul_right_comm C D]
  exact mul_le_mul hs (hy he) (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))

end Body
end UniqueCFT.Rigidity.Velocity
end
