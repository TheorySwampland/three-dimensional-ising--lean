module

public import UniqueCFT.Entropy.Purification.Row
public import UniqueCFT.Entropy.Purification.Integral
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds for individual rows of the mutual information

A scalar matrix-unit test supplies the reference term. The two
Cauchy inequalities against the row vector and the adjoint row give
a common envelope for every partner algebra.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Chart

open Set MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {F P : VonNeumannAlgebra H} {n : ℕ} {Ω : H} {t : ℝ} (e : Chart F n)

/-- Reference subtraction with the actual weight of the row. -/
def rowGap (Ω : H) (P : VonNeumannAlgebra H) (i : Fin n) (t : ℝ) :=
  e.rowResolvent Ω P i t - e.spectrum.weights Ω i / (1+t)

theorem rowResolvent_convex (Ω : H) (P : VonNeumannAlgebra H) (i : Fin n) :
    ConvexOn ℝ (Ioi 0) (e.rowResolvent Ω P i) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro s hs t ht x y hx hy hxy
  simp only [smul_eq_mul]
  apply ciSup_le
  intro X
  calc
    _ = x * e.rowObjective Ω i s X.val + y * e.rowObjective Ω i t X.val := by
      have he := congrArg (fun a => a * (2 * (inner ℂ (e.unit i i Ω) (X.val Ω)).re -
        e.spectrum.weights Ω i * ∑ j, ‖star X.val (e.unit i j Ω)‖ ^ 2)) hxy
      unfold rowObjective
      linarith only [he]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (e.rowObjective_le i hs X.property) hx)
      (mul_le_mul_of_nonneg_left (e.rowObjective_le i ht X.property) hy)

theorem rowGap_continuous (Ω : H) (P : VonNeumannAlgebra H) (i : Fin n) :
    ContinuousOn (e.rowGap Ω P i) (Ioi 0) := by
  refine ((e.rowResolvent_convex Ω P i).continuousOn isOpen_Ioi).sub
    (continuousOn_const.div (continuousOn_const.add continuousOn_id) ?_)
  exact fun _ ht => (add_pos one_pos (mem_Ioi.mp ht)).ne'

theorem norm_unit_sq (Ω : H) (i j : Fin n) :
    ‖e.unit i j Ω‖ ^ 2 = e.spectrum.weights Ω j := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (e.unit i j Ω), ← expect_star_mul, e.unit_star,
    e.unit_mul, ite_eq_left rfl]
  exact congrArg Complex.re ((e.ray j).expect_eq Ω)

theorem rowResolvent_lower (hΩ : ‖Ω‖ = 1) (P : VonNeumannAlgebra H)
    (i : Fin n) (ht : 0 < t) :
    e.spectrum.weights Ω i / (1+t) ≤ e.rowResolvent Ω P i t := by
  let c := 1 / (1+t)
  let X := (c : ℂ) • e.unit i i
  have hm : X ∈ join F P := le_join_left F P
    (F.toStarSubalgebra.smul_mem (e.unit_mem i i) (c : ℂ))
  have hn (j : Fin n) : ‖star X (e.unit i j Ω)‖ ^ 2 =
      c ^ 2 * e.spectrum.weights Ω j := by
    rw [show X = _ from rfl, star_smul, Complex.star_def, Complex.conj_ofReal, e.unit_star,
      smul_apply, ← mul_apply_eq_comp, e.unit_mul, ite_eq_left rfl, norm_smul, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, e.norm_unit_sq]
  refine le_trans (le_of_eq ?_) (e.rowObjective_le i ht hm)
  rw [rowObjective]
  simp only [hn, ← Finset.mul_sum, e.spectrum.sum_weights hΩ, mul_one]
  have hu : (inner ℂ (e.unit i i Ω) (e.unit i i Ω)).re = ‖e.unit i i Ω‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  simp only [X, smul_apply, inner_smul_right, Complex.re_ofReal_mul, hu,
    norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, e.norm_unit_sq]
  unfold c
  field_simp
  ring

private theorem quadratic_bound {p a b c : ℝ} (hp : 0 ≤ p) (ht : 0 < t)
    (hb : 0 ≤ b) (h₁ : a^2 ≤ p*b) (h₂ : a^2 ≤ c) :
    2*a - (t*b + p*c) ≤ p/(t+p^2) := by
  rcases hp.eq_or_lt with he | hp
  · subst p
    simp only [zero_mul, add_zero, zero_div] at h₁ ⊢
    nlinarith only [h₁, mul_nonneg ht.le hb]
  have hi : (t + p^2) * a^2 ≤ p * (t*b + p*c) := by
    nlinarith only [mul_le_mul_of_nonneg_left h₁ ht.le, mul_le_mul_of_nonneg_left h₂ (sq_nonneg p)]
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [mul_le_mul_of_nonneg_left hi (show 0 ≤ t + p^2 by positivity),
    sq_nonneg (p - (t+p^2)*a)]

theorem rowResolvent_sharp (hΩ : ‖Ω‖ = 1) (P : VonNeumannAlgebra H)
    (i : Fin n) (ht : 0 < t) :
    e.rowResolvent Ω P i t ≤ e.spectrum.weights Ω i / (t + e.spectrum.weights Ω i ^ 2) := by
  apply ciSup_le
  intro Y
  let X := Y.val
  let a := (inner ℂ (e.unit i i Ω) (X Ω)).re
  have h₁ : |a| ≤ ‖e.unit i i Ω‖ * ‖X Ω‖ :=
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have h₂ : |a| ≤ ‖star X (e.unit i i Ω)‖ := by
    unfold a
    rw [← ContinuousLinearMap.adjoint_inner_left X]
    exact (Complex.abs_re_le_norm _).trans
      ((norm_inner_le_norm _ _).trans_eq (by rw [hΩ, mul_one]; rfl))
  refine quadratic_bound ((e.ray i).weight_nonneg Ω) ht (sq_nonneg _) ?_ ?_
  · simpa only [sq_abs, mul_pow, e.norm_unit_sq] using!
      pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  · calc
      _ ≤ ‖star X (e.unit i i Ω)‖ ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h₂ 2
      _ ≤ _ := Finset.single_le_sum (fun j _ => sq_nonneg ‖star X (e.unit i j Ω)‖)
        (Finset.mem_univ i)

theorem rowGap_integrable (hΩ : ‖Ω‖ = 1) (P : VonNeumannAlgebra H) (i : Fin n) :
    IntegrableOn (e.rowGap Ω P i) (Ioi 0) := by
  refine row_integrable (p := e.spectrum.weights Ω i) ((e.ray i).weight_nonneg Ω)
    (e.rowGap_continuous Ω P i) fun t ht => ?_
  rw [rowGap, sub_add_cancel]
  exact ⟨sub_nonneg.mpr (e.rowResolvent_lower hΩ P i ht), e.rowResolvent_sharp hΩ P i ht⟩

theorem rowGap_zero (hΩ : ‖Ω‖ = 1) (P : VonNeumannAlgebra H) (i : Fin n)
    (hp : e.spectrum.weights Ω i = 0) (ht : 0 < t) : e.rowGap Ω P i t = 0 := by
  have h₁ := e.rowResolvent_lower hΩ P i ht
  have h₂ := e.rowResolvent_sharp hΩ P i ht
  rw [rowGap]
  simp only [hp, zero_div, sub_zero] at h₁ h₂ ⊢
  exact le_antisymm h₂ h₁

end UniqueCFT.Entropy.PulseWord.Algebra.Chart
end
