module

public import UniqueCFT.Analysis.Rigidity.Velocity.Refine
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A transverse estimate at a nearby direction controls the gap
from a vector to the multiple of the edge determined by projection. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open InnerProductSpace Set Filter
open scoped Topology RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d u q : E} {C ε : ℝ}

def transverse (q : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - rankOne ℝ q q

def rate (d u : E) : ℝ := if d = 0 then 1 else ⟪d,u⟫ / ‖d‖^2

theorem rate_mem (hC : 1 ≤ C) (h : ‖d‖^2 ≤ ⟪d,u⟫) (hu : ‖u‖ ≤ C*‖d‖) :
    rate d u ∈ Icc (1:ℝ) C := by
  rw [rate]
  split
  · exact ⟨le_rfl,hC⟩
  next hd =>
    have hp := sq_pos_of_pos (norm_pos_iff.mpr hd)
    refine ⟨(le_div_iff₀ hp).mpr (by simpa using h),(div_le_iff₀ hp).mpr ?_⟩
    exact (real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans_eq (by ring))

theorem rate_mul (d u : E) : rate d u * ‖d‖^2 = ⟪d,u⟫ := by
  by_cases hd : d = 0
  · simp [hd]
  rw [rate,ite_eq_right hd,div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hd))]

theorem transverse_apply (d u : E) :
    transverse (NormedSpace.normalize d) u = u - rate d u • d := by
  by_cases hd : d = 0
  · simp [transverse,hd]
  rw [transverse,sub_apply,ContinuousLinearMap.id_apply,rankOne_apply,
    NormedSpace.normalize,real_inner_smul_left,smul_smul,rate,ite_eq_right hd]
  congr 2
  rw [div_eq_mul_inv,← inv_pow]
  ring

theorem transverse_self (d : E) : transverse (NormedSpace.normalize d) d = 0 := by
  by_cases hd : d = 0
  · simp [hd]
  rw [transverse_apply,rate,ite_eq_right hd,real_inner_self_eq_norm_sq,
    div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr hd)),one_smul,sub_self]

theorem transverse_continuous : Continuous (transverse (E := E)) :=
  continuous_const.sub ((rankOne ℝ).continuous.clm_apply continuous_id)

theorem transverse_small (hε : 0 < ε) (q : E) (C : ℝ) :
    ∀ᶠ u in 𝓝 q, ‖transverse u - transverse q‖*C+C*‖transverse u - transverse q‖ ≤ ε := by
  have h := (transverse_continuous.sub (continuous_const (y := transverse q))).norm
  exact ((h.mul continuous_const).add (continuous_const.mul h)).continuousAt.tendsto.eventually_le_const
    (by simp [hε])

theorem rate_error (hC : 0 ≤ C) (hu : ‖u‖ ≤ C*‖d‖)
    (hq : ‖transverse q u‖ ≤ C*‖transverse q d‖)
    (h : ‖transverse (NormedSpace.normalize d) - transverse q‖*C+
      C*‖transverse (NormedSpace.normalize d) - transverse q‖ ≤ ε) :
    ‖u - rate d u • d‖ ≤ ε * ‖d‖ := by
  let P := transverse (NormedSpace.normalize d) - transverse q
  have h₁ : ‖transverse q d‖ ≤ ‖P‖*‖d‖ := by
    simpa only [P,sub_apply,transverse_self,zero_sub,norm_neg]
      using P.le_opNorm d
  have h₂ := (P.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
  have h₃ := hq.trans (mul_le_mul_of_nonneg_left h₁ hC)
  have he : u - rate d u • d = P u + transverse q u := by
    unfold P
    rw [← transverse_apply,sub_apply,sub_add_cancel]
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add h₂ h₃).trans ?_)
  rw [← mul_assoc,← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

end UniqueCFT.Rigidity.Velocity
end
