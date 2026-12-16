module

public import UniqueCFT.Analysis.Rigidity.Chain.PairGradient
public import UniqueCFT.Analysis.Rigidity.Chain.PairPower
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A small preimage of the residual, up to a higher power. Separation
would produce a functional detecting the residual despite the small
derivative of its pairing. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open Set Metric Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem dual_radius (a : E →L[ℝ] ℝ) {R B : ℝ} (hR : 0 < R)
    (h : ∀ y ∈ closedBall (0:E) R, a y ≤ B) : R * ‖a‖ ≤ B := by
  have hb : 0 ≤ B := (map_zero a).symm.le.trans (h _ (mem_closedBall_self hR.le))
  rw [mul_comm,← le_div_iff₀ hR]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hb hR.le)
  intro x hx
  have hp : R • x ∈ closedBall (0:E) R := by
    rw [mem_closedBall_zero_iff,norm_smul_of_nonneg hR.le,hx,mul_one]
  have hn : -(R • x) ∈ closedBall (0:E) R := by
    rw [mem_closedBall_zero_iff,norm_neg]
    exact mem_closedBall_zero_iff.mp hp
  have hh := h _ hn
  rw [map_neg] at hh
  have hu : |a (R • x)| ≤ B := abs_le.mpr ⟨neg_le.mp hh,h _ hp⟩
  rwa [map_smul,smul_eq_mul,abs_mul,abs_of_pos hR,mul_comm,← le_div_iff₀ hR,
    ← Real.norm_eq_abs] at hu

theorem dual_witness (L : E →L[ℝ] E) (y : E) {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (h : ∀ a : E →L[ℝ] ℝ, ‖a‖ = 1 → R * ‖a.comp L‖ ≤ ‖y‖ → a y ≤ r) :
    ∃ v : E, ‖v‖ ≤ R ∧ ‖L v - y‖ ≤ r := by
  by_contra hn
  have hd : Disjoint (L '' closedBall (0:E) R) (closedBall y r) := by
    rw [disjoint_left]
    rintro _ ⟨v,hv,rfl⟩ hy
    exact hn ⟨v,mem_closedBall_zero_iff.mp hv,by rwa [←dist_eq_norm,← mem_closedBall]⟩
  obtain ⟨a,s,t,ha,hst,hb⟩ := geometric_hahn_banach_closed_compact
    ((convex_closedBall (0:E) R).linear_image L.toLinearMap)
    (((isCompact_closedBall (0:E) R).image L.continuous).isClosed)
    (convex_closedBall y r) (isCompact_closedBall _ _) hd
  have hs : 0 < s := by
    have hh := ha _ ⟨0,mem_closedBall_self hR.le,rfl⟩
    simpa using hh
  have hy := hb _ (mem_closedBall_self hr.le)
  have hy' := hs.trans (hst.trans hy)
  have h₁ : R * ‖a.comp L‖ ≤ s :=
    dual_radius _ hR fun z hz => (ha _ ⟨z,hz,rfl⟩).le
  have h₂ : r * ‖a‖ ≤ a y - t := by
    apply dual_radius _ hr
    intro z hz
    have hu : y-z ∈ closedBall y r := by
      rw [mem_closedBall,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
      exact mem_closedBall_zero_iff.mp hz
    have hh := hb _ hu
    rw [map_sub] at hh
    linarith only [hh]
  have hn₀ : 0 < ‖a‖ := norm_pos_iff.mpr fun hz =>
    hy'.ne' (by rw [hz]; rfl)
  have hu : a y ≤ ‖a‖ * ‖y‖ := (le_abs_self _).trans
    (by rw [←Real.norm_eq_abs]; exact a.le_opNorm _)
  have hd' : R * ‖a.comp L‖ ≤ ‖a‖ * ‖y‖ := h₁.trans ((hst.trans hy).le.trans hu)
  have hv := h (‖a‖⁻¹ • a) (by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn₀.le),inv_mul_cancel₀ hn₀.ne']) (by
    rw [ContinuousLinearMap.smul_comp,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn₀.le),
      mul_left_comm,inv_mul_le_iff₀ hn₀]
    exact hd')
  rw [smul_apply,smul_eq_mul,inv_mul_le_iff₀ hn₀] at hv
  linarith only [hv,h₂,hs,hst]

theorem pair_witness {f : E → E} (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) :
    ∃ β ∈ Ioo (0:ℝ) 1, ∃ η ∈ Ioo (0:ℝ) 1, ∀ᶠ x in 𝓝 (0:E), ∃ v : E,
      ‖v‖ ≤ ‖f x‖^η ∧ ‖fderiv ℝ f x v - f x‖ ≤ ‖f x‖^(1+β) := by
  obtain ⟨t,ht,C,hC,h⟩ := pair_gradient hf hz 1
  obtain ⟨β,hβ,η,hη,hp⟩ := pair_power ht
  have ht₀ : Tendsto (fun x => ‖f x‖) (𝓝 0) (𝓝 0) := by
    simpa only [hz,norm_zero] using hf.continuousAt.norm.tendsto
  refine ⟨β,hβ,η,hη,?_⟩
  filter_upwards [h,ht₀.eventually (hp (2*C) (by positivity)),
    ht₀.eventually (gt_mem_nhds zero_lt_one)] with x hx hpow h₁
  rcases (norm_nonneg (f x)).eq_or_lt with he|he
  · refine ⟨0,?_,?_⟩
    · rw [norm_zero]
      exact Real.rpow_nonneg (norm_nonneg _) _
    rw [map_zero,zero_sub,norm_neg,←he]
    exact Real.rpow_nonneg le_rfl _
  apply dual_witness _ _ (Real.rpow_pos_of_pos he _) (Real.rpow_pos_of_pos he _)
  intro a ha hd
  have hs : ‖a.comp (fderiv ℝ f x)‖ ≤ ‖f x‖^(1-η) := by
    rw [Real.rpow_sub he,Real.rpow_one,le_div_iff₀ (Real.rpow_pos_of_pos he _),mul_comm]
    exact hd
  have hw : ‖f x‖ ≤ ‖f x‖^(1-η) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge he h₁.le (sub_le_self (1:ℝ) hη.1.le)
  apply (le_abs_self _).trans
  refine hpow he.le _ (abs_nonneg _) ((hx _ ha.le).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left hs hC.le,mul_le_mul_of_nonneg_left hw hC.le]

end UniqueCFT.Rigidity.Chain
end
