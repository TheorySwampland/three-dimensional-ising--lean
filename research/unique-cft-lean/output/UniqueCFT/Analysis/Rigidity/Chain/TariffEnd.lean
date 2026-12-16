module

public import UniqueCFT.Analysis.Rigidity.Chain.Decrease
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At a positive residual the logarithmic decrease of its square
gives a strict saving on each free end. The saving covers the entire
vertical component of the first variation there. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain.Tariff

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {f : E → Y}
    {ω : Form E} {x U : E} {β : ℝ}

theorem end_value (hf : DifferentiableAt ℝ f x) (hx : 0 < ‖f x‖)
    (hU : (-Real.log (‖f x‖^2))/2*‖f x‖^2 ≤ fderiv ℝ (fun z => ‖f z‖^2) x U) :
    ∃ a, HasDerivAt (fun t : ℝ => ‖f (x-t • U)‖) a 0 ∧
      a ≤ -slope (fun z => ‖f z‖) x/4*‖f x‖ := by
  have ht : HasDerivAt (fun t : ℝ => x-t • U) (-U) 0 := by
    simpa only [id,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const U).const_sub x
  have hd := (DifferentiableAt.norm_sq ℝ hf).hasFDerivAt.comp_hasDerivAt_of_eq 0 ht
    (by simp)
  have he := hd.sqrt (by simp only [Function.comp_apply,zero_smul,sub_zero]
                         exact (sq_pos_of_pos hx).ne')
  simp only [Function.comp_apply,zero_smul,sub_zero,Real.sqrt_sq (norm_nonneg _),map_neg] at he
  refine ⟨_,he,(div_le_iff₀ (by positivity : 0 < 2*‖f x‖)).mpr ?_⟩
  unfold slope
  linarith only [hU]

theorem end_cap {v : E → ℝ} {a : ℝ}
    (hx : 0 < v x) (hs : 8 ≤ slope v x) (hβ : 0 < β)
    (hd : HasDerivAt (fun t : ℝ => v (x-t • U)) a 0)
    (ha : a ≤ -slope v x/4*v x) (hω : |ω x U| ≤ cap β v x) :
    ∃ b, HasDerivAt (fun t : ℝ => cap β v (x-t • U)) b 0 ∧ b < -|ω x U| := by
  have he := hd.rpow_const (p := 1+β) (Or.inl (by simpa using hx.ne'))
  simp only [zero_smul,sub_zero,add_sub_cancel_left] at he
  refine ⟨_,he,lt_of_lt_of_le ?_ (neg_le_neg hω)⟩
  have h : a < -v x := by linarith only [ha,mul_le_mul_of_nonneg_right hs hx.le,hx]
  have hb : a*(1+β) < -v x := by linarith only [h,mul_neg_of_neg_of_pos (lt_trans h (neg_neg_of_pos hx)) hβ]
  rw [cap,Real.rpow_add hx,Real.rpow_one,←neg_mul]
  exact mul_lt_mul_of_pos_right hb (Real.rpow_pos_of_pos hx _)

theorem end_cost (hf : DifferentiableAt ℝ f x) (hx : 0 < ‖f x‖)
    (hU : (-Real.log (‖f x‖^2))/2*‖f x‖^2 ≤ fderiv ℝ (fun z => ‖f z‖^2) x U)
    (hs : 8 ≤ slope (fun z => ‖f z‖) x) (hβ : 0 < β)
    (hω : |ω x U| ≤ cap β (fun z => ‖f z‖) x) :
    ∃ a : ℝ, HasDerivAt (fun t : ℝ => cap β (fun z => ‖f z‖) (x-t • U)) a 0 ∧
      a < -|ω x U| := by
  obtain ⟨a,hd,ha⟩ := end_value hf hx hU
  exact end_cap hx hs hβ hd ha hω

end UniqueCFT.Rigidity.Chain.Tariff
end
