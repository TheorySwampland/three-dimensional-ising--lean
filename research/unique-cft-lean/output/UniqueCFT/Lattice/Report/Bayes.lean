module

public import UniqueCFT.Lattice.Report.Law
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-! Exact Bayes identities on finite alphabets and a sharp elementary
estimate for deleting a positive likelihood of small oscillation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Law

variable {A B : Type*} [Fintype A] [Fintype B] (p : Law A)
  {L G : A → ℝ}

/-- Multiplication by a likelihood followed by normalization. -/
def tilt (L : A → ℝ) (hL : ∀ a, 0 < L a) : Law A where
  mass a := p.mass a * L a / p.mean L
  positive a := div_pos (mul_pos (p.positive a) (hL a)) (p.mean_pos hL)
  total := by rw [← Finset.sum_div]; exact div_self (p.mean_pos hL).ne'

theorem tilt_mean (hL : ∀ a, 0 < L a) (f : A → ℝ) :
    (p.tilt L hL).mean f = p.mean (fun a => L a * f a) / p.mean L := by
  simp only [mean, tilt, div_mul_eq_mul_div, ← Finset.sum_div, mul_assoc]

theorem tilt_mul_mean (hL : ∀ a, 0 < L a) (f : A → ℝ) :
    p.mean L * (p.tilt L hL).mean f = p.mean (fun a => L a * f a) := by
  rw [p.tilt_mean hL, mul_div_cancel₀ _ (p.mean_pos hL).ne']

/-- Applying two likelihoods successively is the same as conditioning
on their product. -/
theorem tilt_tilt (hL : ∀ a, 0 < L a) (hG : ∀ a, 0 < G a) :
    (p.tilt L hL).tilt G hG =
      p.tilt (fun a => L a * G a) (fun a => mul_pos (hL a) (hG a)) := by
  ext a
  change p.mass a * L a / p.mean L * G a / (p.tilt L hL).mean G = _
  rw [tilt_mean, div_mul_eq_mul_div, div_div_div_cancel_right₀ (p.mean_pos hL).ne',
    mul_assoc]
  rfl

/-- The reverse kernel for one coarse observation. -/
def posterior (K : A → Law B) (b : B) : Law A :=
  p.tilt (fun a => (K a).mass b) (fun a => (K a).positive b)

theorem posterior_mass (K : A → Law B) (b : B) (a : A) :
    (p.posterior K b).mass a = p.mass a * (K a).mass b / (p.bind K).mass b := rfl

/-- An exact inverse step on test functions. -/
theorem posterior_mean (K : A → Law B) (b : B) (f : A → ℝ) :
    (p.bind K).mass b * (p.posterior K b).mean f =
      p.mean (fun a => (K a).mass b * f a) :=
  p.tilt_mul_mean (fun a => (K a).positive b) f

theorem disintegrate (K : A → Law B) (f : A → ℝ) (g : B → ℝ) :
    (p.bind K).mean (fun b => g b * (p.posterior K b).mean f) =
      p.mean (fun a => f a * (K a).mean g) := by
  unfold mean
  simp only [posterior_mass, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc
    _ = ((p.bind K).mass b * (p.mass a * (K a).mass b / (p.bind K).mass b)) *
        (f a * g b) := by ring
    _ = _ := by rw [mul_div_cancel₀ _ ((p.bind K).positive b).ne']; ring

theorem posterior_average (K : A → Law B) (f : A → ℝ) :
    (p.bind K).mean (fun b => (p.posterior K b).mean f) = p.mean f := by
  simpa only [one_mul, mean_const, mul_one] using p.disintegrate K f (fun _ => 1)

/-- If all likelihood values lie in [1,c], their normalized density
differs from one by at most c-1. -/
theorem tilt_gap (hL : ∀ a, 0 < L a) {c : ℝ} (hlo : ∀ a, 1 ≤ L a) (hhi : ∀ a, L a ≤ c)
    {f : A → ℝ} (hf : ∀ a, |f a| ≤ 1) :
    |(p.tilt L hL).mean f - p.mean f| ≤ c - 1 := by
  have h₁ := p.le_mean hlo
  have h₂ := p.mean_le hhi
  have hc := sub_nonneg.mpr (h₁.trans h₂)
  rw [tilt_mean, div_sub' (p.mean_pos hL).ne', abs_div, abs_of_pos (p.mean_pos hL),
    div_le_iff₀ (p.mean_pos hL)]
  refine le_trans ?_ (le_mul_of_one_le_right hc h₁)
  rw [← mean_const_mul, ← mean_sub]
  apply p.abs_mean_bound
  intro a
  rw [← sub_mul, abs_mul]
  apply (mul_le_of_le_one_right (abs_nonneg _) (hf a)).trans
  exact abs_le.mpr ⟨by linarith only [hlo a, h₂], by linarith only [hhi a, h₁]⟩

/-- The reference likelihood G may depend on arbitrary exterior data.
The estimate only sees the relative variation introduced by L. -/
theorem tilt_compare (hL : ∀ a, 0 < L a) (hG : ∀ a, 0 < G a)
    {c : ℝ} (hlo : ∀ a, G a ≤ L a) (hhi : ∀ a, L a ≤ c * G a)
    {f : A → ℝ} (hf : ∀ a, |f a| ≤ 1) :
    |(p.tilt L hL).mean f - (p.tilt G hG).mean f| ≤ c - 1 := by
  have hp (a) := div_pos (hL a) (hG a)
  have hh := (p.tilt G hG).tilt_gap hp
    (fun a => (one_le_div (hG a)).mpr (hlo a))
    (fun a => (div_le_iff₀ (hG a)).mpr (hhi a)) hf
  rw [tilt_tilt] at hh
  simpa only [mul_div_cancel₀ _ (hG _).ne'] using hh

end UniqueCFT.Report.Law
end
