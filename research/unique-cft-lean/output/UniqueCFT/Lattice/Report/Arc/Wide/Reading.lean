module

public import UniqueCFT.Lattice.Report.Arc.Wide.Control
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At displacements inside the bulk, shift the infinite reverse
reading back to the origin. Its spatial seminorm controls the effect
of a single output label. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Wide

open QFTModel.Ising3D Null
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Classical

variable {Y : Type} {n M j k : ℕ} {F : Row Y} {R : Module.End ℝ ↥(localized Y)}

local instance (priority := high) (Y : Type) : TopologicalSpace ↥(localized Y) := localTopology Y

theorem gauge_shift_change (p : ℕ) (f : ↥(localized Y)) (i : Site) (x : Site → Y) (a : Y) :
    length (latticeRadius i)^p *
      |(shiftMap Y i f).val x - (shiftMap Y i f).val (Function.update x 0 a)| ≤
        2^(p+1) * Null.gauge p f := by
  have hf : 0 ≤ Null.gauge p f := apply_nonneg _ _
  cases he : latticeRadius i with
  | zero =>
    rw [show length 0 = 1 by simp [length],one_pow,one_mul]
    refine (abs_sub _ _).trans ((add_le_add (gauge_point p f _) (gauge_point p f _)).trans ?_)
    rw [←two_mul,pow_succ']
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right zero_le_two
      (one_le_pow₀ one_le_two)) hf
  | succ m =>
    have hs : ∀ t ∈ box m, Projection.shift i x t =
        Projection.shift i (Function.update x 0 a) t := by
      intro t ht
      have hx : i+t ≠ 0 := by
        intro h
        have hu := mem_box_iff_latticeRadius_le.mp ht
        have hh := IsingI.Harnack.radius_symm (0:Site) i
        rw [sub_zero,he,show 0-i=t by rw [←h,add_sub_cancel_left]] at hh
        omega
      exact (Function.update_of_ne hx _ _).symm
    have hl : length (m+1) ≤ 2 * length m := by
      unfold length
      push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) m]
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (length_pos _).le hl p)
      (abs_nonneg ((shiftMap Y i f).val x - (shiftMap Y i f).val (Function.update x 0 a)))
    refine hh.trans ?_
    rw [mul_pow,mul_assoc]
    refine (mul_le_mul_of_nonneg_left (gauge_gap p f hs) (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_succ _)) hf

def Accurate (F : Row Y) (R : Module.End ℝ ↥(localized Y)) (M : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ j m : ℕ, M*(m+1) ≤ j → ∀ (x e : Site → Y) (f : ↥(localized Y)),
    Reads (box m) f.val → (∀ y, |f.val y| ≤ 1) →
    length j^5 * |F j x e f.val - (R f).val x| ≤ C

theorem Accurate.scale (h : Accurate F R M) (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j m : ℕ, M*(m+1) ≤ j → ∀ (x e : Site → Y) (f : ↥(localized Y)),
      Reads (box m) f.val → (∀ y, |f.val y| ≤ D) →
      length j^5 * |F j x e f.val - (R f).val x| ≤ C := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨D*C,mul_nonneg hD.le hC,fun j m hj x e f hf hb => ?_⟩
  have hx := h j m hj x e (D⁻¹ • f) (fun y z hy => congrArg (D⁻¹ * ·) (hf y z hy))
    (fun y => by
      rw [Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hD),
        inv_mul_le_iff₀ hD,mul_one]
      exact hb y)
  rw [Submodule.coe_smul,map_smul,map_smul,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,
    smul_eq_mul,←mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hD),mul_left_comm,inv_mul_le_iff₀ hD] at hx
  exact hx

theorem bulk_size (hM : 0 < M) (hj : 2*M*(n*k+1) ≤ j) :
    M*(n*k + j/(2*M) + 1) ≤ j ∧ k ≤ j ∨ n = 0 := by
  by_cases hn : n = 0
  · exact .inr hn
  apply Or.inl
  have ht := Nat.mul_div_le j (2*M)
  have hs : 2*M*(n*k+1) = 2*(M*(n*k)+M) := by ring
  rw [hs] at hj
  rw [Nat.mul_assoc] at ht
  have hk := Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero hn)
  have hm := Nat.le_mul_of_pos_left (n*k) hM
  rw [Nat.mul_add,Nat.mul_add,mul_one]
  omega

end UniqueCFT.Report.Arc.Wide
end
