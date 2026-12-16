module

public import UniqueCFT.Lattice.Report.Spatial.Action
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.DeriveFintype

/-! The full cubic point group. A row of a signed permutation
selects an input coordinate and changes its sign if requested. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial

open QFTInfra.Foundation QFTModel.Ising3D

@[ext] structure Cube where
  axis : Equiv.Perm (Fin 3)
  reverse : Fin 3 → Bool
  deriving Fintype

namespace Cube

instance : Group Cube where
  one := ⟨Equiv.refl _,fun _ => false⟩
  mul a b := ⟨a.axis.trans b.axis,fun i => xor (a.reverse i) (b.reverse (a.axis i))⟩
  inv a := ⟨a.axis.symm,fun i => a.reverse (a.axis.symm i)⟩
  one_mul a := by
    apply Cube.ext
    · rfl
    funext i
    exact Bool.false_xor _
  mul_one a := by
    apply Cube.ext
    · rfl
    funext i
    exact Bool.xor_false _
  mul_assoc a b c := by
    apply Cube.ext
    · rfl
    funext i
    exact Bool.xor_assoc _ _ _
  inv_mul_cancel a := by
    apply Cube.ext
    · exact a.axis.symm_trans_self
    funext i
    exact Bool.xor_self _

def negative : Cube := ⟨Equiv.refl _,fun _ => true⟩

def sign {E : Type*} [Neg E] (b : Bool) (x : E) : E := if b then -x else x

def act {E : Type*} [Neg E] (a : Cube) (x : Fin 3 → E) (i : Fin 3) :=
  sign (a.reverse i) (x (a.axis i))

theorem sign_xor {E : Type*} [AddGroup E] (b c : Bool) (x : E) :
    sign (xor b c) x = sign b (sign c x) := by
  cases b <;> cases c <;> simp [sign]

theorem act_mul {E : Type*} [AddGroup E] (a b : Cube) (x : Fin 3 → E) :
    (a*b).act x = a.act (b.act x) :=
  funext fun _ => sign_xor _ _ _

theorem act_one {E : Type*} [Neg E] (x : Fin 3 → E) : (1:Cube).act x = x := rfl

theorem act_neg {E : Type*} [Neg E] (x : Fin 3 → E) : negative.act x = -x := rfl

theorem act_add {E : Type*} [AddCommGroup E] (a : Cube) (x y : Fin 3 → E) :
    a.act (x+y) = a.act x+a.act y := by
  funext i
  cases h : a.reverse i <;> simp [act,sign,h,add_comm]

theorem act_sub {E : Type*} [AddCommGroup E] (a : Cube) (x y : Fin 3 → E) :
    a.act (x-y) = a.act x-a.act y := by
  funext i
  cases h : a.reverse i <;> simp [act,sign,h,sub_eq_add_neg,add_comm]

theorem act_smul (a : Cube) (c : ℝ) (x : Point 2) : a.act (c • x) = c • a.act x := by
  funext i
  cases h : a.reverse i <;> simp [act,sign,h]

def site (a : Cube) : Equiv.Perm Site where
  toFun := a.act
  invFun := a⁻¹.act
  left_inv x := by rw [← act_mul,inv_mul_cancel,act_one]
  right_inv x := by rw [← act_mul,mul_inv_cancel,act_one]

theorem site_apply (a : Cube) (x : Site) (i : Fin 3) :
    a.site x i = sign (a.reverse i) (x (a.axis i)) := rfl

theorem site_point (a : Cube) (t : ℝ) (i : Site) :
    a.act (latticePoint t i) = latticePoint t (a.site i) := by
  funext j
  cases h : a.reverse j <;> simp [latticePoint,act,sign,h,site_apply]

theorem norm_le (a : Cube) (x : Point 2) : ‖a.act x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have h : ‖a.act x i‖ = ‖x (a.axis i)‖ := by
    cases he : a.reverse i <;> simp [act,sign,he]
  exact h.trans_le (norm_le_pi_norm _ _)

theorem norm (a : Cube) (x : Point 2) : ‖a.act x‖ = ‖x‖ := by
  apply le_antisymm (a.norm_le x)
  simpa only [← act_mul,inv_mul_cancel,act_one] using (a⁻¹).norm_le (a.act x)

theorem cell (a : Cube) {n : ℕ} (hn : Odd n) (x : Site) :
    a.site x ∈ Seam.cell n 0 ↔ x ∈ Seam.cell n 0 := by
  obtain ⟨m,rfl⟩ := hn
  rw [Seam.mem_cell,Seam.mem_cell]
  simp only [smul_zero,sub_zero,site_apply]
  constructor
  · intro h i
    have hh := h (a.axis.symm i)
    rw [Equiv.apply_symm_apply,sign] at hh
    split at hh <;> omega
  intro h i
  have hh := h (a.axis i)
  rw [sign]
  split <;> omega

end Cube
end UniqueCFT.Report.Spatial
end
