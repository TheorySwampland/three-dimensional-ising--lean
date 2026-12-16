module

public import UniqueCFT.Analysis.Rigidity.Chain.Tariff
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An edge comparable to an endpoint residual can be cut. Its
extra fee pays for the two new free ends as well as the work lost. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain.Tariff

open Set Metric Filter
open scoped Topology

variable {β ε K M c : ℝ}

private theorem cover (hb : β ∈ Ioo (0:ℝ) 1) (he : 0 < ε) (hK : 0 ≤ K) (hM : 0 < M) :
    ∃ R > (0:ℝ), ∀ s ∈ Icc (0:ℝ) R, ∀ d ≥ (0:ℝ), s ≤ M*d →
      K*s*d + 2*s^(1+β) ≤ ε*(s^(β/4)*d^(β/4))*d := by
  let D := (K+2*M)*M^(β/4)
  have ht := hb.1
  have hh : ContinuousAt (fun r : ℝ => D*r^(β/2)) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 _ (.inr (by positivity)))
  have hz : D*(0:ℝ)^(β/2) < ε := by
    rw [Real.zero_rpow (by positivity : β/2 ≠ 0),mul_zero]
    exact he
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (hh.tendsto.eventually_le_const hz)
  refine ⟨min r 1,lt_min hr zero_lt_one,fun s hs d hd hm => ?_⟩
  rcases hs.1.eq_or_lt with h₀|h₀
  · rw [← h₀,Real.zero_rpow (by positivity : 1+β ≠ 0),
      Real.zero_rpow (by positivity : β/4 ≠ 0)]
    simp
  have h₁ := hs.2.trans (min_le_right _ _)
  have h₂ := h (show s ∈ closedBall (0:ℝ) r from mem_closedBall_zero_iff.mpr
    (by rw [Real.norm_eq_abs,abs_of_pos h₀]; exact hs.2.trans (min_le_left _ _)))
  have hp : s ≤ s^β := Real.self_le_rpow_of_le_one h₀.le h₁ hb.2.le
  calc
    _ ≤ (K+2*M)*s^β*d := by
      rw [Real.rpow_add h₀,Real.rpow_one]
      linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hK) hd,
        mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg h₀.le β)]
    _ = (K+2*M)*s^(β/2)*s^(β/4)*s^(β/4)*d := by
      rw [mul_assoc (K+2*M) _ (s^(β/4)),← Real.rpow_add h₀,
        mul_assoc (K+2*M) _ (s^(β/4)),← Real.rpow_add h₀]
      ring_nf
    _ ≤ (K+2*M)*s^(β/2)*s^(β/4)*(M*d)^(β/4)*d := by
      gcongr
    _ = D*s^(β/2)*(s^(β/4)*d^(β/4))*d := by rw [Real.mul_rpow hM.le hd]; unfold D; ring
    _ ≤ _ := by gcongr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cutoff_radius (hb : β ∈ Ioo (0:ℝ) 1) (he : 0 < ε) (hK : 0 ≤ K) :
    ∃ R > (0:ℝ), ∀ (v : E → ℝ) (ω : Form E) (x y : E),
      0 ≤ v x → 0 ≤ v y → v x+v y ≤ R →
      ‖ω x‖ ≤ K*v x → ‖ω y‖ ≤ K*v y → |v y-v x| ≤ K*‖y-x‖ →
      fee β ε v x y < |edge ω x y| + cap β v x + cap β v y → short v 1 x y := by
  obtain ⟨R,hR,h⟩ := cover hb he hK (show 0 < K+2 by positivity)
  refine ⟨R,hR,fun v ω x y hx hy hs hu hw hl hf => ?_⟩
  have hd : ‖y-x‖ < min (v x) (v y) := by
    by_contra! ht
    have hm : v x+v y ≤ (K+2)*‖y-x‖ := by
      rcases min_choice (v x) (v y) with h|h
      · rw [h] at ht
        linarith only [ht,(abs_le.mp hl).2]
      rw [h] at ht
      linarith only [ht,(abs_le.mp hl).1]
    have he' := edge_le ω
      (hu.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hy) hK))
      (hw.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hx) hK))
    have hp : 0 ≤ 1+β := add_nonneg zero_le_one hb.1.le
    have h₁ := Real.rpow_le_rpow hx (le_add_of_nonneg_right hy) hp
    have h₂ := Real.rpow_le_rpow hy (le_add_of_nonneg_left hx) hp
    have h₃ := h (v x+v y) ⟨add_nonneg hx hy,hs⟩ ‖y-x‖ (norm_nonneg _) hm
    unfold cap fee at hf
    linarith only [hf,he',h₁,h₂,h₃,mul_nonneg
      (mul_nonneg he.le (add_nonneg hx hy)) (norm_nonneg (y-x))]
  exact ⟨(norm_nonneg _).trans_lt (hd.trans_le (min_le_left _ _)),
      (norm_nonneg _).trans_lt (hd.trans_le (min_le_right _ _)),by rw [one_mul]; exact hd.le⟩

end UniqueCFT.Rigidity.Chain.Tariff
end
