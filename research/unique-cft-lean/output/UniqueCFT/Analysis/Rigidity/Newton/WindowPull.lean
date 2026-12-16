module

public import UniqueCFT.Analysis.Rigidity.Newton.WindowLift
import Mathlib.Tactic.Positivity

/-! Undo ramification on a fixed interval of slopes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Metric
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : (E × ℝ) × ℝ → ℝ} {a : E} {p q k : ℕ} {M ρ : ℝ}

theorem Window.pull (W : Window f g a p q k M ρ) (P : Pattern g a (-M) M k) :
    ∃ P' : Pattern f a (-ρ) ρ k, ∀ b ∈ P'.B, b (a,0) = 0 := by
  obtain ⟨D,hD,ε,hε,he⟩ := W.lifted P
  have hB := expanded_zero (B := P.B) W.p_pos W.q_pos a
  have hb := expanded_branches W.p_pos P.branch q
  refine ⟨⟨_,hb,?_,D,hD,min ε (ε^p),lt_min hε (pow_pos hε p),?_⟩,hB⟩
  · intro b h
    rw [hB _ h]
    exact ⟨neg_lt_zero.mpr W.width,W.width⟩
  intro y hy R hR u hu
  let t := R^((p:ℝ)⁻¹)
  have ht : t ∈ Ioc (0:ℝ) ε :=
    ⟨Real.rpow_pos_of_pos hR.1 _,(Real.rpow_le_rpow hR.1.le
      (hR.2.trans (min_le_right _ _)) (by positivity : 0 ≤ (p:ℝ)⁻¹)).trans_eq
      (Real.pow_rpow_inv_natCast hε.le W.p_pos.ne')⟩
  have heq : t^p = R := Real.rpow_inv_natCast_pow hR.1.le W.p_pos.ne'
  obtain ⟨hl,hc⟩ := he y (ball_subset_ball (min_le_left _ _) hy) t ht u (abs_le.mpr hu)
  rw [heq] at hl hc
  refine ⟨hl,?_⟩
  intro z hz S hS w hw
  let s := S^((p:ℝ)⁻¹)
  have hs : s ∈ Ioc (0:ℝ) t :=
    ⟨Real.rpow_pos_of_pos hS.1 _,Real.rpow_le_rpow hS.1.le hS.2 (by positivity)⟩
  have heq' : s^p = S := Real.rpow_inv_natCast_pow hS.1.le W.p_pos.ne'
  have hh := hc z (ball_subset_ball (min_le_left _ _) hz) s hs w (abs_le.mpr hw)
  rwa [heq'] at hh

end UniqueCFT.Rigidity.Newton
end
