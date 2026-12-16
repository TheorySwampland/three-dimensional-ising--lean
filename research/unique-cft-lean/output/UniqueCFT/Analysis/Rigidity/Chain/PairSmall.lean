module

public import UniqueCFT.Analysis.Rigidity.Chain.PairGradient
public import UniqueCFT.Analysis.Rigidity.Chain.PairPower
public import UniqueCFT.Analysis.Rigidity.Curl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Where the derivative of the residual in a unit direction is
small, its pairing in the same direction has an extra power of the
residual. The loss exponents are independent of the constant in
the derivative estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {G : E → E →L[ℝ] E →L[ℝ] ℝ} {K : ℝ}

theorem pair_dual_bound {x U : E} {B : ℝ} (hg : ‖G x‖ ≤ B)
    (hs : ∀ a b, |G x (fderiv ℝ f x a) b - G x (fderiv ℝ f x b) a| ≤
      K*‖f x‖*‖a‖*‖b‖) (hu : ‖U‖ ≤ 1) :
    ‖((G x).flip U).comp (fderiv ℝ f x)‖ ≤ |K| * ‖f x‖ + B*‖fderiv ℝ f x U‖ := by
  have hb := (norm_nonneg (G x)).trans hg
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,Real.norm_eq_abs,add_mul]
  refine (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ (G x (fderiv ℝ f x U) y))).trans ?_
  apply add_le_add
  · have h₁ := (hs y U).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K)
        (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _))
    exact h₁.trans (mul_le_of_le_one_right (by positivity) hu)
  rw [← Real.norm_eq_abs]
  exact (G x).le_of_opNorm₂_le_of_le hg le_rfl le_rfl

omit [NormedSpace ℝ E] in
private theorem bounded_norm {Y : Type*} [NormedAddCommGroup Y] {g : E → Y}
    (hg : ContinuousAt g 0) : ∀ᶠ x in 𝓝 (0:E), ‖g x‖ < ‖g 0‖+1 :=
  hg.norm.eventually (eventually_lt_nhds (lt_add_one _))

theorem pair_small [FiniteDimensional ℝ E] (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0)
    (hg : ContinuousAt G 0) (hs : ∀ᶠ x in 𝓝 (0:E), ∀ a b,
      |G x (fderiv ℝ f x a) b - G x (fderiv ℝ f x b) a| ≤ K*‖f x‖*‖a‖*‖b‖) :
    ∃ β ∈ Ioo (0:ℝ) 1, ∃ η ∈ Ioo (0:ℝ) 1, ∀ D > (0:ℝ),
      ∀ᶠ x in 𝓝 (0:E), ∀ U : E, ‖U‖ ≤ 1 → ‖fderiv ℝ f x U‖ ≤ D*‖f x‖^(1-η) →
        |paired G f x U| ≤ ‖f x‖^(1+β) := by
  let B := ‖G 0‖+1
  have hB : 0 < B := by unfold B; positivity
  have hb := bounded_norm (g := G) hg
  obtain ⟨t,ht,C,hC,h⟩ := pair_gradient hf hz B
  obtain ⟨β,hβ,η,hη,hpow⟩ := pair_power ht
  refine ⟨β,hβ,η,hη,fun D hD => ?_⟩
  have hzero : Tendsto (fun x => ‖f x‖) (𝓝 0) (𝓝 0) := by
    simpa only [hz,norm_zero] using hf.continuousAt.norm.tendsto
  filter_upwards [hb,hs,h,hzero.eventually (hpow (C*(1+|K|+B*D)) (by positivity)),
    hzero.eventually (gt_mem_nhds zero_lt_one)] with x hx hsx ht' hp hr
  intro U hU hu
  have ha : ‖(G x).flip U‖ ≤ B := by
    refine ((G x).flip.le_opNorm U).trans ?_
    rw [ContinuousLinearMap.opNorm_flip]
    exact (mul_le_of_le_one_right (norm_nonneg (G x)) hU).trans hx.le
  apply hp (norm_nonneg _) _ (abs_nonneg _)
  refine (ht' _ ha).trans ?_
  have hu' := pair_dual_bound (G := G) (f := f) (x := x) (B := B) hx.le hsx hU
  have hu₀ : ‖f x‖ ≤ ‖f x‖^(1-η) := by
    rcases (norm_nonneg (f x)).eq_or_lt with he|he
    · exact he.symm.le.trans (Real.rpow_nonneg (norm_nonneg _) _)
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge he hr.le (sub_le_self (1:ℝ) hη.1.le)
  rw [mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC.le
  linarith only [hu₀,hu',mul_le_mul_of_nonneg_left hu hB.le,
    mul_le_mul_of_nonneg_left hu₀ (abs_nonneg K)]

end UniqueCFT.Rigidity.Chain
end
