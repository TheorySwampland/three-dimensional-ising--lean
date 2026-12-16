module

public import UniqueCFT.Geometry.Polygon.Radial
public import UniqueCFT.Geometry.Polygon.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The fixed center for every rotation in the radial family. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Polygon

open Set Real Metric

variable {n : ℕ} {q r : ℝ} {z : ℂ}

theorem radial_trig (hn : 2 ≤ n) :
    (1 + cos (turn n)) * tan (turn n / 2) = sin (turn n) ∧
      sin (turn n) * tan (turn n / 2) = 1 - cos (turn n) := by
  have hc : 0 < cos (turn n/2) := cos_pos_of_mem_Ioo
    ⟨by linarith only [(turn_half hn).1, pi_pos], by linarith only [(turn_half hn).2, pi_pos]⟩
  have he := sin_sub (turn n) (turn n/2)
  have hf := cos_sub (turn n) (turn n/2)
  rw [sub_half] at he hf
  rw [tan_eq_sin_div_cos]
  constructor <;> field_simp <;> linarith only [he, hf]

theorem radialVertex_cycle (hn : 2 ≤ n) (q r : ℝ) :
    (cycle n : ℂ) * radialVertex n q r =
      radialVertex n q r + (side n q r) • (cycle n : ℂ) := by
  obtain ⟨ha,hb⟩ := radial_trig hn
  apply Complex.ext <;>
    simp only [radialVertex, side, cycle, Circle.coe_exp, Complex.mul_re, Complex.mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul, cos_neg, sin_neg] <;>
    linarith only [congrArg (fun x => (q-r) * x) ha,congrArg (fun x => (q-r) * x) hb]

theorem mem_centered_cycle (hn : 2 ≤ n) (q r : ℝ) (z : ℂ) :
    (cycle n : ℂ) * z ∈ centered n q r ↔ z ∈ centered n q r := by
  cases n with
  | zero => omega
  | succ m =>
    let l := side (m+1) q r
    have hp : prepend l (fun _ : Fin m => l) = (fun _ => l) := by
      funext i
      exact Fin.cases rfl (fun j => by simp [prepend]) i
    have ha : append (fun _ : Fin m => l) l = (fun _ => l) := by
      funext i
      exact Fin.lastCases (by simp [append]) (fun j => by simp [append]) i
    have h := mem_cycle (z - radialVertex (m+1) q r) (fun _ : Fin m => l) l r
    have he : offset m l = (side (m+1) q r) • (cycle (m+1) : ℂ) := by
      rw [offset,cycle_last,smul_neg,neg_smul]
    rw [hp, ha, body_const, he, mul_sub, radialVertex_cycle hn, ← sub_sub,
      add_sub_cancel] at h
    exact h.symm

theorem mem_centered_turn (hn : 2 ≤ n) (q r : ℝ) (z : ℂ) (k : ℕ) :
    (↑(cycle n ^ k) : ℂ) * z ∈ centered n q r ↔ z ∈ centered n q r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Circle.coe_mul, mul_assoc, mem_centered_cycle hn, ih]

theorem mem_centered_reverse (hn : 2 ≤ n) (q r : ℝ) (z : ℂ) (k : ℕ) :
    (↑((cycle n ^ k)⁻¹) : ℂ) * z ∈ centered n q r ↔ z ∈ centered n q r := by
  rw [← mem_centered_turn hn q r _ k, ← mul_assoc, ← Circle.coe_mul, mul_inv_cancel,
    Circle.coe_one, one_mul]

theorem support_reverse (n k : ℕ) (θ : ℝ) (z : ℂ) :
    support θ ((↑((cycle n ^ k)⁻¹) : ℂ) * z) = support (θ + k * turn n) z := by
  rw [cycle, ← Circle.exp_natCast_mul, ← Circle.exp_neg, mul_neg, neg_neg]
  simp only [support_apply, Circle.coe_exp, Complex.mul_re, Complex.mul_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sin_add, cos_add]
  ring

theorem support_turn (n k : ℕ) (θ : ℝ) (z : ℂ) :
    support (θ + k * turn n) ((↑(cycle n ^ k) : ℂ) * z) = support θ z := by
  rw [← support_reverse, ← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]

theorem centered_support (hn : 2 ≤ n) {θ : ℝ} (hθ : θ ∈ Icc 0 (turn n))
    (hz : z ∈ centered n q r) (k : ℕ) :
    support (θ + k * turn n) z < support θ (radialVertex n q r) + r := by
  have hm := (mem_centered_reverse hn q r z k).mpr hz
  have h := support_rounded hθ (show _ - _ ∈ rounded _ _ _ from hm)
  rw [map_sub, support_reverse] at h
  exact sub_lt_iff_lt_add'.mp h

end UniqueCFT.Geometry.Polygon
end
