module

public import StressTensor.IsingIII.RealTime.Oscillation.Scalar
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A time test against two uniformly smooth vector curves. In one
derivative there are exactly three choices of the differentiated factor.
The bound is uniform in the operator and both vectors. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Oscillation

open MeasureTheory Filter
open scoped ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u : ℝ → ℂ} {v w : ℝ → E} {N : ℕ} {X Y : ℝ} {B : ℝ → ℝ}

def amplitude (A : E →L[ℂ] E) (u : ℝ → ℂ) (v w : ℝ → E) (t : ℝ) :=
  u t * ⟪v t, A (w t)⟫_ℂ

theorem amplitude_smooth (A : E →L[ℂ] E) (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (amplitude A u v w) :=
  hu.mul (hv.inner ℂ ((A.restrictScalars ℝ).contDiff.comp hw))

theorem amplitude_deriv (A : E →L[ℂ] E) (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) :
    deriv (amplitude A u v w) = amplitude A (deriv u) v w +
      (amplitude A u v (deriv w) + amplitude A u (deriv v) w) := by
  funext t
  have hd : HasDerivAt (fun s => A (w s)) (A (deriv w t)) t :=
    (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      ((contDiff_infty_iff_deriv.mp hw).1 t).hasDerivAt
  have h := ((contDiff_infty_iff_deriv.mp hu).1 t).hasDerivAt.fun_mul
    (((contDiff_infty_iff_deriv.mp hv).1 t).hasDerivAt.inner ℂ hd)
  simpa only [amplitude, Pi.add_apply, mul_add] using! h.deriv

theorem amplitude_bound (A : E →L[ℂ] E) (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    (hx : ∀ k t, ‖iteratedDeriv k v t‖ ≤ X) (hy : ∀ k t, ‖iteratedDeriv k w t‖ ≤ Y)
    (hb : ∀ k ≤ N, ∀ t, ‖iteratedDeriv k u t‖ ≤ B t) (t : ℝ) :
    ‖iteratedDeriv N (amplitude A u v w) t‖ ≤ 3 ^ N * B t * ‖A‖ * X * Y := by
  induction N generalizing u v w with
  | zero =>
    have h₁ := hx 0 t
    have h₂ := hy 0 t
    have h₃ := hb 0 le_rfl t
    rw [iteratedDeriv_zero] at h₁ h₂ h₃
    rw [iteratedDeriv_zero, amplitude, norm_mul, pow_zero, one_mul]
    have ha := (norm_inner_le_norm (𝕜 := ℂ) (v t) (A (w t))).trans
      (mul_le_mul h₁ ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)))
        (norm_nonneg _) ((norm_nonneg _).trans h₁))
    exact (mul_le_mul h₃ ha (norm_nonneg _) ((norm_nonneg _).trans h₃)).trans_eq (by ring)
  | succ N ih =>
    have hu' := (contDiff_infty_iff_deriv.mp hu).2
    have hv' := (contDiff_infty_iff_deriv.mp hv).2
    have hw' := (contDiff_infty_iff_deriv.mp hw).2
    have hb' : ∀ k ≤ N, ∀ s, ‖iteratedDeriv k u s‖ ≤ B s :=
      fun k hk => hb k (Nat.le_succ_of_le hk)
    have h₁ := ih hu' hv hw hx hy (fun k hk s => by
      rw [← iteratedDeriv_succ']; exact hb _ (Nat.succ_le_succ hk) s)
    have h₂ := ih hu hv hw' hx (fun k s => by
      rw [← iteratedDeriv_succ']; exact hy _ s) hb'
    have h₃ := ih hu hv' hw (fun k s => by
      rw [← iteratedDeriv_succ']; exact hx _ s) hy hb'
    have ha := (amplitude_smooth A hu' hv hw).of_le (m := (N : ℕ∞ω)) (by simp)
    have hc := (amplitude_smooth A hu hv hw').of_le (m := (N : ℕ∞ω)) (by simp)
    have hd := (amplitude_smooth A hu hv' hw).of_le (m := (N : ℕ∞ω)) (by simp)
    rw [iteratedDeriv_succ', amplitude_deriv A hu hv hw,
      iteratedDeriv_add (g := amplitude A u v (deriv w) + amplitude A u (deriv v) w)
        ha.contDiffAt (hc.add hd).contDiffAt,
      iteratedDeriv_add hc.contDiffAt hd.contDiffAt]
    refine (norm_add_le _ _).trans ((add_le_add h₁
      ((norm_add_le _ _).trans (add_le_add h₂ h₃))).trans_eq ?_)
    rw [pow_succ]
    ring

theorem amplitude_decay (ξ : ℝ) (A : E →L[ℂ] E) (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    (hx : ∀ k t, ‖iteratedDeriv k v t‖ ≤ X) (hy : ∀ k t, ‖iteratedDeriv k w t‖ ≤ Y)
    (hi : Integrable B) (hb : ∀ k ≤ N, ∀ t, ‖iteratedDeriv k u t‖ ≤ B t) :
    ‖∫ t, wave ξ t * amplitude A u v w t‖ ≤
      6 ^ N * (∫ t, B t) * ‖A‖ / (1 + |ξ|) ^ N * X * Y := by
  have hh := amplitude_smooth A hu hv hw
  have hc : ∀ k ≤ N, ∀ᵐ t ∂volume, ‖iteratedDeriv k (amplitude A u v w) t‖ ≤
      3 ^ N * B t * ‖A‖ * X * Y := by
    intro k hk
    refine Eventually.of_forall fun t => ?_
    have hX := (norm_nonneg _).trans (hx 0 t)
    have hY := (norm_nonneg _).trans (hy 0 t)
    have hB := (norm_nonneg _).trans (hb 0 (Nat.zero_le N) t)
    refine (amplitude_bound A hu hv hw hx hy (fun j hj => hb j (hj.trans hk)) t).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hk) hB) (norm_nonneg _)) hX) hY
  have ht := (((hi.const_mul (3 ^ N)).mul_const ‖A‖).mul_const X).mul_const Y
  have hj (k : ℕ) (hk : k ≤ N) : Integrable (iteratedDeriv k (amplitude A u v w)) :=
    ht.mono' (hh.continuous_iteratedDeriv k (by simp)).aestronglyMeasurable (hc k hk)
  have h₀ := integral_mono_ae (hj 0 (Nat.zero_le N)).norm ht (hc 0 (Nat.zero_le N))
  rw [iteratedDeriv_zero] at h₀
  refine (decay_of_bound ξ hh hj h₀ (integral_mono_ae (hj N le_rfl).norm ht (hc N le_rfl))).trans_eq ?_
  simp only [integral_mul_const, integral_const_mul]
  rw [show (6:ℝ) = 2 * 3 by norm_num, mul_pow]
  ring

end StressTensor.IsingIII.RealTime.Oscillation
end
