module

public import UniqueCFT.Analysis.Rigidity.Velocity.LogNormalize
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On a fixed annulus use its outer logarithm to normalize the
whole configuration. Chords keep the prescribed logarithmic rate
at every positive separation, with no lower cutoff. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.LogBound

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v x y : E} {r C ε : ℝ}

structure Deep (C ε r : ℝ) : Prop where
  positive : 0 < r
  small : r ≤ Real.exp (-(2*(C+3)))
  speed : 0 < -Real.log r
  room : C+3 ≤ ε*(-Real.log r)

theorem deep (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ R > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) R, Deep C ε r := by
  let T := max (2*(C+3)) ((C+3)/ε)
  refine ⟨Real.exp (-T),Real.exp_pos _,fun r hr => ?_⟩
  have h := Real.log_le_log hr.1 hr.2
  rw [Real.log_exp] at h
  have hm : T ≤ -Real.log r := le_neg.mpr (by linarith only [h])
  have ht := (le_max_left (2*(C+3)) ((C+3)/ε)).trans hm
  refine ⟨hr.1,hr.2.trans (Real.exp_le_exp.mpr (neg_le_neg (le_max_left _ _))),
    by linarith only [hC,ht],?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ hε).mp ((le_max_right _ _).trans hm)

def divide (r : ℝ) (u : E) := (-Real.log r)⁻¹ • u

theorem Deep.chord (h : Deep C ε r) (hu : ‖v-(-Real.log ‖x‖) • x‖ ≤ C*‖x‖) :
    ‖divide r v-(Real.log ‖x‖/Real.log r) • x‖ ≤ ε*‖x‖ := by
  have he : Real.log ‖x‖/Real.log r = (-Real.log r)⁻¹ * (-Real.log ‖x‖) := by
    rw [div_eq_mul_inv,inv_neg,neg_mul_neg,mul_comm]
  rw [divide,he,← smul_smul,← smul_sub,norm_smul_of_nonneg (inv_nonneg.mpr h.speed.le),
    inv_mul_le_iff₀ h.speed]
  exact hu.trans ((mul_le_mul_of_nonneg_right
    (show C ≤ ε*(-Real.log r) by linarith only [h.room]) (norm_nonneg x)).trans_eq (by ring))

theorem Deep.edge (h : Deep C ε r) (hu : ‖v-u-(-Real.log ‖y-x‖) • (y-x)‖ ≤ C*‖y-x‖) :
    ‖divide r v-divide r u-(Real.log ‖y-x‖/Real.log r) • (y-x)‖ ≤ ε*‖y-x‖ := by
  rw [divide,divide,← smul_sub]
  exact h.chord hu

theorem Deep.vertex_log (h : Deep C ε r) (hx : |Real.log ‖x‖-Real.log r| ≤ 3)
    (hu : ‖u-(-Real.log ‖x‖) • x‖ ≤ C*‖x‖) :
    ‖divide r u-x‖ ≤ ε*‖x‖ := by
  rw [divide,show (-Real.log r)⁻¹ • u-x =
    (-Real.log r)⁻¹ • (u-(-Real.log r) • x) by rw [smul_sub,inv_smul_smul₀ h.speed.ne'],
    norm_smul_of_nonneg (inv_nonneg.mpr h.speed.le),inv_mul_le_iff₀ h.speed]
  rw [show u-(-Real.log r) • x =
      u-(-Real.log ‖x‖) • x + (Real.log r-Real.log ‖x‖) • x by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_sub_comm]
  linarith only [hu,mul_le_mul_of_nonneg_right hx (norm_nonneg x),
    mul_le_mul_of_nonneg_right h.room (norm_nonneg x)]

theorem Deep.vertex (h : Deep C ε r) (hx : r/4 ≤ ‖x‖ ∧ ‖x‖ ≤ r)
    (hu : ‖u-(-Real.log ‖x‖) • x‖ ≤ C*‖x‖) :
    ‖divide r u-x‖ ≤ ε*‖x‖ := by
  have hp : 0 < ‖x‖ := (div_pos h.positive (by norm_num : (0:ℝ) < 4)).trans_le hx.1
  have hl := Real.log_le_log hp hx.2
  have hm := Real.log_le_log (div_pos h.positive (by norm_num : (0:ℝ) < 4)) hx.1
  rw [Real.log_div h.positive.ne' (by norm_num)] at hm
  have ht : Real.log r-Real.log ‖x‖ ≤ 3 := by
    linarith only [hm,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  exact h.vertex_log (by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hl)]; exact ht) hu

theorem Deep.eval (h : Deep C ε r) {F : E → ℝ} (hu : 0 ≤ fderiv ℝ F x u) :
    0 ≤ fderiv ℝ F x (divide r u) := by
  rw [divide,map_smul,smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr h.speed.le) hu

end UniqueCFT.Rigidity.Velocity.LogBound
end
