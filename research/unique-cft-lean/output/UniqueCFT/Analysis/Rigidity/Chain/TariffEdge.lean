module

public import UniqueCFT.Analysis.Rigidity.Chain.Tariff
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! First variation of a short trapezoidal edge. Subtract the two
endpoint terms before estimating. The skew part of the one-form and
its derivative oscillation then cost only the length times the two
residual values. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain.Tariff

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {v : E → ℝ} {ω : Form E} {K c : ℝ} {x y U V : E}

private theorem moving (x U : E) :
    HasDerivAt (fun t : ℝ => x - t • U) (-U) 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const U).const_sub x

private theorem linearize (hx : DifferentiableAt ℝ ω x) (U : E) :
    HasDerivAt (fun t : ℝ => ω (x - t • U)) (fderiv ℝ ω x (-U)) 0 := by
  have h := hx.hasFDerivAt
  have hd : HasFDerivAt ω (fderiv ℝ ω x) (x - (0:ℝ) • U) := by simpa only [zero_smul,sub_zero]
  exact hd.comp_hasDerivAt _ (moving x U)

theorem edge_rate (hx : DifferentiableAt ℝ ω x) (hy : DifferentiableAt ℝ ω y) (U V : E) :
    HasDerivAt (fun t : ℝ => edge ω (x - t • U) (y - t • V))
      ((fderiv ℝ ω x (-U) (y-x) + ω x (-V - -U) +
        (fderiv ℝ ω y (-V) (y-x) + ω y (-V - -U)))/2) 0 := by
  have h := (moving y V).sub (moving x U)
  simpa only [edge,Pi.add_apply,Pi.sub_apply,zero_smul,sub_zero] using
    (((linearize hx U).clm_apply h).add ((linearize hy V).clm_apply h)).div_const 2

variable (hS : Convex ℝ S) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hd : ∀ x ∈ S, DifferentiableAt ℝ ω x)
    (ho : ∀ x ∈ S, ∀ y ∈ S, |v x-v y| ≤ K*‖y-x‖ ∧
      ‖fderiv ℝ ω x - fderiv ℝ ω y‖ ≤ K*(v x+v y+‖y-x‖))
    (hs : ∀ x ∈ S, ∀ u t, |fderiv ℝ ω x u t - fderiv ℝ ω x t u| ≤
      2*(K*v x)*‖u‖*‖t‖)

include hS hK hc hd ho hs

private theorem leg (hx : x ∈ S) (hy : y ∈ S) (h : short v c x y) (hu : ‖U‖ ≤ 1) :
    |ω y U - ω x U - fderiv ℝ ω x U (y-x)| ≤
      K*(4+(K+1)*c)*(v x+v y)*‖y-x‖ := by
  let M := (2+(K+1)*c)*(v x+v y)
  have hxv := h.1
  have hyv := h.2.1
  have hxy : ‖y-x‖ ≤ c * (v x+v y) :=
    h.2.2.trans (mul_le_mul_of_nonneg_left
      ((min_le_left _ _).trans (le_add_of_nonneg_right hyv.le)) hc)
  have ht : ‖ω y - ω x - fderiv ℝ ω x (y-x)‖ ≤ K*M*‖y-x‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := ω)
      (f' := fderiv ℝ ω) (φ := fderiv ℝ ω x)
      (s := S ∩ closedBall x ‖y-x‖) (fun a h => (hd a h.1).hasFDerivAt.hasFDerivWithinAt)
      ?_ (hS.inter (convex_closedBall _ _)) ⟨hx,mem_closedBall_self (norm_nonneg _)⟩
      ⟨hy,by rw [mem_closedBall,dist_eq_norm]⟩
    intro z hz
    have hz' : ‖z-x‖ ≤ ‖y-x‖ := by rw [←dist_eq_norm,←mem_closedBall]; exact hz.2
    obtain ⟨h₁,h₂⟩ := ho _ hx _ hz.1
    rw [norm_sub_rev]
    refine h₂.trans (mul_le_mul_of_nonneg_left ?_ hK)
    unfold M
    linarith only [(abs_le.mp h₁).1,hxy,hz',hyv,
      mul_le_mul_of_nonneg_left (hz'.trans hxy) hK]
  have he := ((ω y - ω x - fderiv ℝ ω x (y-x)).le_opNorm U).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hu).trans ht)
  rw [Real.norm_eq_abs,sub_apply,sub_apply] at he
  have hg := (hs x hx (y-x) U).trans
    (mul_le_of_le_one_right (by positivity) hu)
  unfold M at he
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,
    (abs_le.mp hg).1,(abs_le.mp hg).2,mul_nonneg (mul_nonneg hK hyv.le) (norm_nonneg (y-x))]

theorem edge_derivative (hx : x ∈ S) (hy : y ∈ S) (h : short v c x y)
    (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1) :
    ∃ a, HasDerivAt (fun t : ℝ => edge ω (x - t • U) (y - t • V)) a 0 ∧
      |a - ω x U + ω y V| ≤ K*(4+(K+1)*c)*(v x+v y)*‖y-x‖ := by
  refine ⟨_,edge_rate (hd _ hx) (hd _ hy) U V,?_⟩
  have h₁ := leg hS hK hc hd ho hs hx hy h hu
  have h' : short v c y x :=
    ⟨h.2.1,h.1,by rw [norm_sub_rev,min_comm]; exact h.2.2⟩
  have h₂ := leg hS hK hc hd ho hs hy hx h' hv
  rw [norm_sub_rev x y,← neg_sub y x,map_neg,add_comm (v y)] at h₂
  simp only [map_neg,neg_apply,neg_sub_neg,map_sub] at h₁ h₂ ⊢
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2]

end UniqueCFT.Rigidity.Chain.Tariff
end
