module

public import UniqueCFT.Conformal.Diamond.Completed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! Fixed boxes of admissible rescaled translations on the two sides
of each displaced diamond. The source radius is three times the
microscopic length, and the two boxes are independent of this length. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Future

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open GNS.Spectrum
open UniqueCFT.Geometry.Wedge (conjugate)

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hR : IsWightmanReconstruction μ R)
    {T a ρ h : ℝ} {y : Point 2}

private theorem speed_bound (y : Point 2) : speed y ≤ 3 * ‖y‖ := by
  have h (i : Fin 3) : |y i| ≤ ‖y‖ := norm_le_pi_norm y i
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (h 1) 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) (h 2) 2
  rw [sq_abs] at h₁ h₂
  have hc : Real.sqrt (y 1 ^ 2 + y 2 ^ 2) ≤ 2 * ‖y‖ := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by nlinarith only [h₁,h₂,sq_nonneg ‖y‖]⟩
  unfold speed
  linarith only [hc,h 0]

theorem inner_of_box (hh : 0 < h) (h₁ : T+ρ < -3*h) (h₂ : 3*h < T+a-ρ)
    (hy : ‖y‖ ≤ 1) :
    conjugate (GNS.translationUnitary R (h • y)) (completed hμ hR (-ρ) (2*ρ)) ≤
      completed hμ hR T a := by
  have hm : ‖h • y‖ ≤ h := by
    rw [norm_smul,Real.norm_of_nonneg hh.le]
    exact mul_le_of_le_one_right hh.le hy
  apply completed_inside
  constructor
  · rw [sub_eq_add_neg, ← neg_smul]
    exact Magnetic.future_of_speed (by linarith only [h₁,hm,speed_bound (h • y)])
  · rw [sub_eq_add_neg, add_comm]
    have hn := speed_bound (-(h • y))
    rw [norm_neg] at hn
    exact Magnetic.future_of_speed (by linarith only [h₂,hm,hn])

theorem dual_of_box (hh : 0 < h) (h₁ : -(T-ρ) < 198*h) (h₂ : T+a+ρ < 198*h)
    (hy : ‖y - (200:ℝ) • Diamond.space 0‖ < 1) :
    conjugate (GNS.translationUnitary R (h • y)) (completed hμ hR (-ρ) (2*ρ)) ≤
      (completed hμ hR T a).commutant := by
  have hc (i : Fin 3) : |(y - (200:ℝ) • Diamond.space 0) i| < 1 :=
    (norm_le_pi_norm _ i).trans_lt hy
  have h₀ := hc 0
  have hx := hc 1
  norm_num [Diamond.space,Pi.single_apply] at h₀ hx
  have h₃ := mul_lt_mul_of_pos_left
    (show (198:ℝ) < y 1 - y 0 by linarith [(abs_lt.mp h₀).2,(abs_lt.mp hx).1]) hh
  have h₄ := mul_lt_mul_of_pos_left
    (show (198:ℝ) < y 1 + y 0 by linarith [(abs_lt.mp h₀).1,(abs_lt.mp hx).1]) hh
  apply completed_outside
  change -(T-ρ) < h*y 1 - h*y 0 ∧ T-ρ+(a+2*ρ) < h*y 1 + h*y 0
  constructor <;> linarith

theorem small_inner (hh : 0 < h) (hT : T = 40*h/2-40*h ∨ T = -(40*h)/2-40*h)
    (hy : ‖y - 0‖ < 1) :
    conjugate (GNS.translationUnitary R (h • y)) (completed hμ hR (-(3*h)) (2*(3*h))) ≤
      completed hμ hR T (2*(40*h)) := by
  rw [sub_zero] at hy
  exact inner_of_box hμ hR hh (by rcases hT with h | h <;> linarith)
    (by rcases hT with h | h <;> linarith) hy.le

theorem small_dual (hh : 0 < h) (hT : T = 40*h/2-40*h ∨ T = -(40*h)/2-40*h)
    (hy : ‖y - (200:ℝ) • Diamond.space 0‖ < 1) :
    conjugate (GNS.translationUnitary R (h • y)) (completed hμ hR (-(3*h)) (2*(3*h))) ≤
      (completed hμ hR T (2*(40*h))).commutant :=
  dual_of_box hμ hR hh (by rcases hT with h | h <;> linarith)
    (by rcases hT with h | h <;> linarith) hy

end UniqueCFT.Diamond.Future
end
