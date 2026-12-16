module

public import UniqueCFT.Conformal.Pressure.Cost.Limit
import Mathlib.Tactic.Ring

/-! Polarization of the heat loss. Its imaginary mixed coefficient is
controlled by positivity. A second estimate retains the loss of the
sum, which makes the bound little-oh on the form domain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Displacement

open Diamond.Domain Geometry.Wedge Complex Filter
open scoped InnerProductSpace ENNReal Topology ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : TubeAxis H} {U : Flow (Motion H)}
    (h : ∀ t : ℝ, ∀ x, A.act t x = U t x)
    {u : ℝ}

def form (A : TubeAxis H) (x y : H) (u : ℝ) : ℂ :=
  ⟪x, y - heat A u y⟫_ℂ

def cross (A : TubeAxis H) (x y : H) (u : ℝ) : ℝ :=
  2 * (form A x y u).im / u

theorem form_self (x : H) : (form A x x u).re = loss A x u := by
  rw [form, inner_sub_right, sub_re, loss]
  exact congrArg (· - _) (inner_self_eq_norm_sq (𝕜 := ℂ) _)

include h

theorem form_symm (hu : 0 ≤ u) (x y : H) :
    form A y x u = conj (form A x y u) := by
  rw [form, form, inner_sub_right, inner_sub_right, map_sub, inner_conj_symm,
    inner_conj_symm, heat_inner h hu]

theorem loss_expand (hu : 0 ≤ u) (x y : H) (z : ℂ) :
    loss A (x + z • y) u =
      loss A x u + (z.re^2 + z.im^2) * loss A y u +
      2 * (z.re * (form A x y u).re - z.im * (form A x y u).im) := by
  have he : form A (x + z • y) (x + z • y) u =
      form A x x u + z * form A x y u +
      conj z * (form A y x u + z * form A y y u) := by
    unfold form
    rw [map_add, map_smul, add_sub_add_comm, ← smul_sub, inner_add_left,
      inner_smul_left, inner_add_right, inner_smul_right, inner_add_right, inner_smul_right]
  rw [← form_self, ← form_self, ← form_self, he, form_symm h hu x y]
  simp only [add_re, add_im, mul_re, mul_im, conj_re, conj_im]
  ring

theorem cross_le (hu : 0 < u) (x y : H) :
    cross A x y u ≤ loss A x u / u + loss A y u / u := by
  have hp := loss_nonneg h (x + I • y) hu.le
  rw [loss_expand h hu.le, I_re, I_im] at hp
  rw [cross, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hp]) hu.le

theorem cross_deficit (hu : 0 < u) (x y : H) (a : ℝ) :
    a * cross A x y u + loss A (x + y) u / u ≤
      2 * (loss A x u / u) + (2 + a^2) * (loss A y u / u) := by
  have hp := loss_nonneg h (x + (-1 + (a : ℂ) * I) • y) hu.le
  rw [loss_expand h hu.le] at hp
  have hs := loss_expand h hu.le x y 1
  rw [one_smul, one_re, one_im] at hs
  simp [add_re, mul_re, add_im, mul_im] at hp
  rw [cross, ← mul_div_assoc, ← add_div, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hp, hs]) hu.le

theorem loss_diagonal (hu : 0 ≤ u) (x : H) : loss A (x + x) u = 4 * loss A x u := by
  have he := loss_expand h hu x x 1
  rw [one_smul, one_re, one_im, form_self] at he
  linarith only [he]

theorem real_rate_limit {x : H} (hx : cost A x ≠ ⊤) :
    Tendsto (fun u => loss A x u / u) (𝓝[>] 0) (𝓝 (cost A x).toReal) := by
  refine ((ENNReal.tendsto_toReal hx).comp (rate_tendsto h x)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hp : 0 < u := hu
  exact ENNReal.toReal_ofReal (div_nonneg (loss_nonneg h x hp.le) hp.le)

theorem real_rate_le {x : H} (hx : cost A x ≠ ⊤) (hu : 0 < u) :
    loss A x u / u ≤ (cost A x).toReal := by
  have he := ENNReal.toReal_mono hx (rate_le_cost A x hu)
  rwa [rate, ENNReal.toReal_ofReal (div_nonneg (loss_nonneg h x hu.le) hu.le)] at he

theorem real_rate_anti (x : H) {s : ℝ} (hu : 0 < u) (hs : u ≤ s) :
    loss A x s / s ≤ loss A x u / u := by
  have he := ENNReal.toReal_mono (show rate A x u ≠ ⊤ from ENNReal.ofReal_ne_top)
    (rate_anti h x hu hs)
  have ht := hu.le.trans hs
  rwa [rate, rate, ENNReal.toReal_ofReal (div_nonneg (loss_nonneg h x ht) ht),
    ENNReal.toReal_ofReal (div_nonneg (loss_nonneg h x hu.le) hu.le)] at he

end UniqueCFT.Entropy.Pressure.Displacement
end
