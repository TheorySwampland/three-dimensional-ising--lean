module

public import UniqueCFT.Lattice.Report.Arc.Row
public import UniqueCFT.Lattice.Report.ReverseLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Interpolation from local normalized tests to all rapidly
localized readings. At the scale of the finite row, truncate the
reading and spend the spare powers on the discarded part. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null
open scoped Classical

variable {Y : Type} {B C : ℝ} {j k M p d : ℕ} {F : Row Y}

theorem scale_bound (L : ((Site → Y) → ℝ) →ₗ[ℝ] ℝ)
    (hc : 0 ≤ C) (h : ∀ f, (∀ y, |f y| ≤ 1) → |L f| ≤ C)
    (hb : 0 ≤ B) {f : (Site → Y) → ℝ} (hf : ∀ y, |f y| ≤ B) :
    |L f| ≤ C*B := by
  rcases hb.eq_or_lt with he | he
  · have hz : f = 0 := funext fun y => abs_nonpos_iff.mp ((hf y).trans he.ge)
    rw [hz,map_zero,abs_zero]
    exact mul_nonneg hc hb
  have hu := h (B⁻¹ • f) (fun y => by
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr he),inv_mul_le_iff₀ he,mul_one]
    exact hf _)
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr he),inv_mul_le_iff₀ he,mul_comm] at hu
  exact hu

theorem scale_exists (hm : 0 < M) (hj : M ≤ j) :
    ∃ m, M*(m+1) ≤ j ∧ 1+(j:ℝ) ≤ (2*M:ℝ)*(1+m) := by
  obtain ⟨m,he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.div_pos hj hm).ne'
  have hx := Nat.mod_add_div j M
  rw [he,Nat.mul_succ] at hx
  have hz := Nat.mod_lt j hm
  refine ⟨m,by rw [Nat.mul_add,Nat.mul_one]; omega,?_⟩
  norm_cast
  rw [Nat.mul_assoc,Nat.mul_add,Nat.mul_one]
  omega

theorem grow_scaled (hc : 0 ≤ C)
    (h : ∀ k x e f, (∀ y, |f y| ≤ 1) → |F k x e f| ≤ C*(1+(k:ℝ))^d)
    (hk : k ≤ j+1) (x e : Site → Y) {f : (Site → Y) → ℝ} (hb : 0 ≤ B)
    (hf : ∀ y, (1+(j:ℝ))^(p+d)*|f y| ≤ B) :
    (1+(j:ℝ))^p*|F k x e f| ≤ C*2^d*B := by
  have hj : 0 < 1+(j:ℝ) := by positivity
  have hu := scale_bound (F k x e) (by positivity) (h k x e)
    (show 0 ≤ B/(1+(j:ℝ))^(p+d) by positivity)
    (fun y => (le_div_iff₀' (by positivity)).mpr (hf y))
  have he : 1+(k:ℝ) ≤ 2*(1+j) := by
    have : (k:ℝ) ≤ j+1 := by exact_mod_cast hk
    linarith only [this,Nat.cast_nonneg (α := ℝ) j]
  refine (mul_le_mul_of_nonneg_left (hu.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) he d) hc) (by positivity))) (by positivity)).trans_eq ?_
  rw [pow_add,mul_pow]
  field_simp

theorem local_part (hm : 0 < M) (a : Y) (j q : ℕ) (f : ↥(localized Y)) :
    ∃ g : (Site → Y) → ℝ, (g = 0 ∨ ∃ m, M*(m+1) ≤ j ∧ Reads (box m) g) ∧
      (∀ y, |g y| ≤ gauge q f) ∧ ∀ y, (1+(j:ℝ))^q*|(f.val-g) y| ≤
        (2*(M:ℝ))^q * gauge q f := by
  rcases le_or_gt M j with hj|hj
  · obtain ⟨m,h₁,h₂⟩ := scale_exists hm hj
    refine ⟨f.val ∘ Radial.cut a m,Or.inr ⟨m,h₁,cut_reads a m f.val⟩,
      fun _ => gauge_point q f _,fun y => ?_⟩
    have he := gauge_gap q f (x := y) (y := Radial.cut a m y) (m := m)
      (fun _ hi => (cut_box a m y hi).symm)
    rw [Pi.sub_apply,Function.comp_apply]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₂ _)
      (abs_nonneg _)).trans ?_
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  refine ⟨0,Or.inl rfl,fun _ => by rw [Pi.zero_apply,abs_zero]; exact apply_nonneg _ _,?_⟩
  intro y
  rw [sub_zero]
  have he : 1+(j:ℝ) ≤ 2*M := by norm_cast; omega
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) he _) (gauge_point q f y)
    (abs_nonneg _) (by positivity)

end UniqueCFT.Report.Arc
end
