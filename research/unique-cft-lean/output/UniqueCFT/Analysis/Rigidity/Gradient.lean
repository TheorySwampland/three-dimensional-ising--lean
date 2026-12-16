module

public import UniqueCFT.Analysis.Rigidity.Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Ordinary gradient inequality for the square of a residual implies
quantitative descent. Only differentiability away from the zero set is
needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W v : E → ℝ} {x : E} {A : E →L[ℝ] ℝ} {c θ : ℝ}

theorem step_of_derivative (hc : 0 < c) (ha : c ≤ ‖A‖) (hd : HasFDerivAt W A x) :
    ∃ᶠ z in 𝓝 x, W z < W x ∧ ‖z-x‖ ≤ 4/c*(W x-W z) := by
  obtain ⟨v,hv⟩ := A.exists_mul_lt_of_lt_opNorm (half_pos hc).le ((half_lt_self hc).trans_le ha)
  rw [Real.norm_eq_abs] at hv
  obtain ⟨u,hu⟩ : ∃ u, c/2*‖u‖ < -A u := by
    rcases le_total 0 (A v) with hp | hn
    · rw [abs_of_nonneg hp] at hv
      exact ⟨-v,by simpa only [map_neg,neg_neg,norm_neg] using hv⟩
    · rw [abs_of_nonpos hn] at hv
      exact ⟨v,hv⟩
  have ht : Tendsto (fun t : ℝ => x+t • u) (𝓝[>] 0) (𝓝 x) := by
    have h : Continuous (fun t : ℝ => x+t • u) := by fun_prop
    simpa only [zero_smul,add_zero] using (h.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin,ht.eventually
    (hd.isLittleO.bound (show 0 < c/4 by positivity))] with t ht he
  have ht' : 0 < t := ht
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs t,abs_of_pos ht',map_smul,smul_eq_mul,
    Real.norm_eq_abs] at he
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht']
  have hle : c*(t*‖u‖) < 4*(W x-W (x+t • u)) := by
    linarith only [(abs_le.mp he).2,mul_lt_mul_of_pos_left hu ht']
  refine ⟨by linarith only [hle,mul_nonneg hc.le (mul_nonneg ht'.le (norm_nonneg u))],?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀' hc]
  exact hle.le

/-- A local gradient inequality for the actual analytic function
`x ↦ (v x)^2`, where `v x` is the nonnegative residual. -/
def Descent.of_gradient (hv : ∀ x, 0 ≤ v x) (hc : 0 < c)
    (hθ : 1/2 ≤ θ) (hθ' : θ < 1)
    (hg : ∀ᶠ x in 𝓝 (0:E), 0 < v x →
      ∃ A : E →L[ℝ] ℝ, HasFDerivAt (fun y => (v y)^2) A x ∧ c*((v x)^2)^θ ≤ ‖A‖) :
    Descent v where
  α := 2*(1-θ)
  B := 4/((1-θ)*c)
  pos := by linarith
  le_one := by linarith
  cost := div_pos (by norm_num) (mul_pos (sub_pos.mpr hθ') hc)
  step := by
    filter_upwards [hg] with x hx
    intro hpos
    obtain ⟨A,hA,hb⟩ := hx hpos
    have hp : 0 < (v x)^2 := by positivity
    have hr := sub_pos.mpr hθ'
    have hd := hA.rpow_const (p := 1-θ) (Or.inl hp.ne')
    have hl : (1-θ)*c ≤ ‖((1-θ)*((v x)^2)^(1-θ-1)) • A‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos hr (Real.rpow_pos_of_pos hp _))]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb (by positivity))
      rw [show 1-θ-1 = -θ by ring,Real.rpow_neg hp.le]
      have h := Real.rpow_pos_of_pos hp θ
      calc
        _ = (1-θ)*c*((((v x)^2)^θ)⁻¹*((v x)^2)^θ) := by rw [inv_mul_cancel₀ h.ne',mul_one]
        _ = _ := by ring
    have he (z : E) : (v z)^(2*(1-θ)) = ((v z)^2)^(1-θ) := by
      simpa only [Nat.cast_ofNat] using Real.rpow_natCast_mul (hv z) 2 (1-θ)
    simp only [he]
    exact step_of_derivative (mul_pos hr hc) hl hd

end UniqueCFT.Rigidity
end
