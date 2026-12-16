module

public import UniqueCFT.Lattice.Report.Bayes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Two posterior means against a common observation density. Comparing
different observation kernels never costs an inverse minimal mass. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Law

variable {X A : Type*} [Fintype X] [Fintype A]
  (p : Law X) {L M f g : X → ℝ}

/-- One contribution, including the evidence weight. -/
def paired (L f g : X → ℝ) : ℝ :=
  p.mean (fun x => L x * f x) * p.mean (fun x => L x * g x) / p.mean L

theorem paired_eq (h : ∀ x, 0 < L x) (f g : X → ℝ) :
    p.paired L f g = p.mean L * (p.tilt L h).mean f * (p.tilt L h).mean g := by
  rw [paired, ← p.tilt_mul_mean h f, ← p.tilt_mul_mean h g]
  have hp := p.mean_pos h
  field_simp

theorem paired_scale (h : ∀ x, 0 < L x) (f g : X → ℝ) {c : ℝ} (hc : 0 < c) :
    p.paired (fun x => c * L x) f g = c * p.paired L f g := by
  simp only [paired, mul_assoc, mean_const_mul]
  have hp := p.mean_pos h
  field_simp

theorem mean_signed_sub (L M : X → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |p.mean (fun x => L x * f x) - p.mean (fun x => M x * f x)| ≤
      p.mean (fun x => |L x - M x|) := by
  rw [← p.mean_sub]
  refine (p.abs_mean_le _).trans (p.mean_mono fun x => ?_)
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf _)

theorem paired_sub (hL : ∀ x, 0 < L x) (hM : ∀ x, 0 < M x)
    (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) :
    |p.paired L f g - p.paired M f g| ≤ 3 * p.mean (fun x => |L x - M x|) := by
  let a := p.tilt L hL
  let b := p.tilt M hM
  have ha := a.abs_mean_bound hg
  have hb := b.abs_mean_bound hf
  have he : p.paired L f g - p.paired M f g =
      (p.mean (fun x => L x * f x) - p.mean (fun x => M x * f x)) * a.mean g +
      (p.mean (fun x => L x * g x) - p.mean (fun x => M x * g x)) * b.mean f -
      (p.mean L - p.mean M) * (a.mean g * b.mean f) := by
    rw [p.paired_eq hL, p.paired_eq hM, ← p.tilt_mul_mean hL,
      ← p.tilt_mul_mean hM, ← p.tilt_mul_mean hL, ← p.tilt_mul_mean hM]
    unfold a b
    ring
  rw [he]
  let d := p.mean (fun x => |L x - M x|)
  rw [show 3 * p.mean (fun x => |L x - M x|) = d + d + d by unfold d; ring]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ha).trans (p.mean_signed_sub L M hf)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans (p.mean_signed_sub L M hg)
  · rw [abs_mul, abs_mul, ← p.mean_sub]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      ((mul_le_of_le_one_right (abs_nonneg _) hb).trans ha)).trans (p.abs_mean_le _)

/-- Averaging the product of the two posterior means over all outputs. -/
def pairing (T : X → Law A) (f g : X → ℝ) : ℝ :=
  (p.bind T).mean (fun u => (p.posterior T u).mean f * (p.posterior T u).mean g)

theorem pairing_sum (T : X → Law A) (f g : X → ℝ) :
    p.pairing T f g = ∑ u, p.paired (fun x => (T x).mass u) f g := by
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [p.paired_eq (fun x => (T x).positive u), ← mul_assoc]
  rfl

theorem pairing_resample (T : X → Law A) (f g : X → ℝ) :
    p.pairing T f g = p.mean (fun x => (T x).mean (fun u => (p.posterior T u).mean f) * g x) := by
  rw [pairing, p.disintegrate T g (fun u => (p.posterior T u).mean f)]
  exact congrArg p.mean (funext fun x => mul_comm _ (g x) |>.symm)

end UniqueCFT.Report.Law
end
