module

public import UniqueCFT.Lattice.Report.Response.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A uniform divided-difference estimate for the actual odd response
profile. After centering the sign, replacing its law costs only the
square of its coefficient. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open Response

def reciprocal (x : ℝ) := 1 / (1+x^2)

theorem reciprocal_bound (x : ℝ) : |reciprocal x| ≤ 1 := by
  rw [reciprocal, abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg x]

theorem reciprocal_change (x y : ℝ) : |reciprocal x - reciprocal y| ≤ |x-y| := by
  have he : reciprocal x - reciprocal y =
      (y-x) * (profile x * reciprocal y + reciprocal x * profile y) := by
    unfold profile reciprocal
    field_simp
    ring
  rw [he,abs_mul,abs_sub_comm y x]
  apply mul_le_of_le_one_right (abs_nonneg _)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_of_le_one_right (abs_nonneg _) (reciprocal_bound y))
    (mul_le_of_le_one_left (abs_nonneg _) (reciprocal_bound x))).trans ?_
  linarith only [profile_bound x,profile_bound y]

def secant (x y : ℝ) := reciprocal x * reciprocal y - profile x * profile y

theorem profile_change (x y : ℝ) : |profile x - profile y| ≤ |x-y| := by
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using profile_lipschitz.dist_le_mul x y

theorem profile_secant (x y : ℝ) : profile x - profile y = (x-y)*secant x y := by
  unfold secant reciprocal profile
  field_simp
  ring

private theorem product_change {a b c d u v : ℝ} (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (h₁ : |a-c| ≤ u) (h₂ : |b-d| ≤ v) : |a*b-c*d| ≤ u+v := by
  apply (abs_sub_le _ (c*b) _).trans
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hb).trans h₁)
    ((mul_le_of_le_one_left (abs_nonneg _) hc).trans h₂)

theorem secant_change (x y u v : ℝ) :
    |secant x y - secant u v| ≤ 2 * (|x-u| + |y-v|) := by
  rw [secant,secant,sub_sub_sub_comm,two_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · exact product_change (reciprocal_bound y) (reciprocal_bound u)
      (reciprocal_change _ _) (reciprocal_change _ _)
  exact product_change ((profile_bound y).trans (by norm_num))
    ((profile_bound u).trans (by norm_num)) (profile_change _ _) (profile_change _ _)

variable {A : Type*} [Fintype A] {H : A → ℝ}

theorem binary_mean (p : Law A) (h : ∀ a, |H a| = 1) (g : ℝ → ℝ) :
    p.mean (fun a => g (H a)) =
      (g 1 + g (-1))/2 + p.mean H * ((g 1 - g (-1))/2) := by
  have he (a : A) : g (H a) =
      (g 1 + g (-1))/2 + H a * ((g 1 - g (-1))/2) := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (h a) with ha|ha <;> rw [ha] <;> ring
  simp_rw [he]
  rw [Law.mean_add,Law.mean_const,Law.mean_mul_const]

theorem center_change (p q : Law A) (h : ∀ a, |H a| = 1) (z w : ℝ) :
    |p.mean (fun a => profile (z+w*(H a-p.mean H))) -
      q.mean (fun a => profile (z+w*(H a-q.mean H)))| ≤
      12 * w^2 * |p.mean H-q.mean H| := by
  let m := p.mean H
  let n := q.mean H
  let F (t a : ℝ) := z+w*(a-t)
  let D := secant (F m 1) (F m (-1))
  have hm : |m| ≤ 1 := p.abs_mean_bound (fun a => (h a).le)
  have hn : |n| ≤ 1 := q.abs_mean_bound (fun a => (h a).le)
  have hi (a : A) : |D - secant (F m (H a)) (F n (H a))| ≤ 12 * |w| := by
    have he : |F m 1 - F m (H a)| ≤ |w| * 2 := by
      rw [show F m 1 - F m (H a) = w*(1-H a) by unfold F; ring, abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by rw [abs_one,h]; norm_num))
        (abs_nonneg _)
    have hf : |F m (-1) - F n (H a)| ≤ |w| * 4 := by
      rw [show F m (-1) - F n (H a) = w*((-1-H a)+(n-m)) by unfold F; ring, abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply (abs_add_le _ _).trans
      apply (add_le_add (abs_sub _ _) (abs_sub _ _)).trans
      rw [abs_neg,abs_one,h]
      linarith only [hm,hn]
    exact (secant_change _ _ _ _).trans (by linarith only [he,hf])
  have he : p.mean (fun a => profile (F m (H a))) - q.mean (fun a => profile (F m (H a))) =
      w * (m-n) * D := by
    rw [binary_mean p h (fun a => profile (F m a)), binary_mean q h (fun a => profile (F m a)),
      profile_secant (F m 1) (F m (-1))]
    change _ + m * _ - (_ + n * _) = _
    unfold D F
    ring
  have hs : p.mean (fun a => profile (F m (H a))) - q.mean (fun a => profile (F n (H a))) =
      q.mean (fun a => w * (m-n) * (D - secant (F m (H a)) (F n (H a)))) := by
    rw [← sub_add_sub_cancel _ (q.mean (fun a => profile (F m (H a)))) _,he,
      ← Law.mean_sub,← q.mean_const (w*(m-n)*D),← Law.mean_add]
    apply congrArg q.mean
    funext a
    rw [profile_secant, show F m (H a) - F n (H a) = w*(n-m) by unfold F; ring]
    ring
  change |p.mean (fun a => profile (F m (H a))) - q.mean (fun a => profile (F n (H a)))| ≤ _
  rw [hs]
  apply q.abs_mean_bound
  intro a
  rw [abs_mul,abs_mul]
  apply (mul_le_mul_of_nonneg_left (hi a) (by positivity : 0 ≤ |w| * |m-n|)).trans
  change _ ≤ 12*w^2 * |m-n|
  rw [← sq_abs w]
  exact le_of_eq (by ring)

end UniqueCFT.Report.Restart
end
