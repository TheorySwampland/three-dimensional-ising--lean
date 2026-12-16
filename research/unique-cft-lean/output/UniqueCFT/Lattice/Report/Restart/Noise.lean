module

public import UniqueCFT.Lattice.Report.Restart.Exchange
public import UniqueCFT.Lattice.Report.Response.Block.Absolute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Separate the signed change of the conditional mean from the cost
of changing the private noise. The first term keeps all cancellations
between distinct cells. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open Response Response.Block Finset

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] {B : ℝ}

def output (p : I → Law A) (H : A → ℝ) (w : I → ℝ) (t : ℝ) :=
  (Law.array p).mean (fun x => profile (t * ∑ i, w i * H (x i)))

def bias (p : I → Law A) (H : A → ℝ) (w : I → ℝ) :=
  ∑ i, w i * (p i).mean H

theorem centered_eq (p : I → Law A) (H : A → ℝ) (w : I → ℝ) (t z : ℝ) :
    centered p H (fun i => t * w i) z =
      (Law.array p).mean (fun x =>
        profile (z + t * ((∑ i, w i * H (x i)) - bias p H w))) := by
  apply congrArg (Law.array p).mean
  funext x
  simp only [noise,mul_assoc,mul_sub,Finset.sum_sub_distrib,bias,Finset.mul_sum]

theorem output_eq (p : I → Law A) (H : A → ℝ) (w : I → ℝ) (t : ℝ) :
    output p H w t = centered p H (fun i => t*w i) (t*bias p H w) := by
  rw [centered_eq]
  simp only [output,mul_sub,add_sub_cancel]

theorem center_square (p q : I → Law A) (H : A → ℝ) (hH : ∀ a, |H a| = 1)
    (w : I → ℝ) (hw : ∀ i, |w i| ≤ B) (r z : ℝ) :
    (centered p H (fun i => r*w i) z - centered q H (fun i => r*w i) z)^2 ≤
      (12 * r^2 * B^2)^2 * (Fintype.card I : ℝ) *
        ∑ i, ((p i).mean H - (q i).mean H)^2 := by
  let d (i : I) := |(p i).mean H - (q i).mean H|
  have hs : (∑ i, d i)^2 ≤ (Fintype.card I : ℝ) * ∑ i, d i ^ 2 := by
    rw [← Finset.card_univ]
    exact sq_sum_le_card_mul_sum_sq
  have he := centered_change p q H hH (fun i => r*w i) z
  have hu : (∑ i, 12*(r*w i)^2 * d i) ≤ (12 * r^2 * B^2) * ∑ i, d i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((hw i).trans (le_abs_self _))) (by positivity)
  rw [← sq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) (he.trans hu) 2).trans
  rw [mul_pow,mul_assoc ((12 * r^2 * B^2)^2)]
  simp only [d,sq_abs] at hs
  exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)

theorem shift_square (p : I → Law A) (H : A → ℝ) (hH : ∀ a, |H a| = 1)
    (w : I → ℝ) (hw : ∀ i, |w i| ≤ B) (t r z : ℝ) :
    (output p H w t - centered p H (fun i => r*w i) z)^2 ≤
      (t-r)^2 * ((Fintype.card I : ℝ) * (2*B)^2) + (t * bias p H w - z)^2 := by
  rw [centered_eq,output,← Law.mean_sub,← sq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) ((Law.array p).abs_mean_le _) 2).trans
  apply (mean_abs_sq _ _).trans
  have he := table_error p w H hw (fun a => (hH a).le) (t-r) (z-r*bias p H w)
  rw [show (t-r) * ∑ i, w i * (p i).mean H - (z-r*bias p H w) =
      t * bias p H w - z by unfold bias; ring] at he
  apply le_trans _ he
  apply Law.mean_mono
  intro x
  have h := profile_change (t * ∑ i, w i * H (x i))
    (z + r * ((∑ i, w i * H (x i)) - bias p H w))
  rw [sq_le_sq]
  exact h.trans_eq (congrArg abs (by ring))

theorem output_square (p q : I → Law A) (H : A → ℝ) (hH : ∀ a, |H a| = 1)
    (w : I → ℝ) (hw : ∀ i, |w i| ≤ B) (t r : ℝ) :
    (output p H w t - output q H w r)^2 ≤
      2 * ((t-r)^2 * ((Fintype.card I : ℝ) * (2*B)^2) +
        (t * bias p H w - r * bias q H w)^2 +
        (12 * r^2 * B^2)^2 * (Fintype.card I : ℝ) *
          ∑ i, ((p i).mean H - (q i).mean H)^2) := by
  let z := r*bias q H w
  let v := centered p H (fun i => r*w i) z
  have h := shift_square p H hH w hw t r z
  have g := center_square p q H hH w hw r z
  rw [output_eq q H w r]
  exact le_trans (b := 2 * ((output p H w t - v)^2 +
      (v - centered q H (fun i => r*w i) z)^2))
    (by linarith only [sq_nonneg (output p H w t - 2*v + centered q H (fun i => r*w i) z)])
    (mul_le_mul_of_nonneg_left (add_le_add h g) zero_le_two)

end UniqueCFT.Report.Restart
end
