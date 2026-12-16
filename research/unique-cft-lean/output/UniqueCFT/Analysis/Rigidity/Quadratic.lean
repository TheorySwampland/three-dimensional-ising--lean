module

public import UniqueCFT.Analysis.Rigidity.Equivalent
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the pairing at the base point to produce an analytic scalar
residual even if the ambient norm is not differentiable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {G : E → E →L[ℝ] E →L[ℝ] ℝ}

def square (G : E → E →L[ℝ] E →L[ℝ] ℝ) (f : E → E) (x : E) : ℝ :=
  G 0 (f x) (f x)

theorem square_analytic (hf : AnalyticAt ℝ f 0) : AnalyticAt ℝ (square G f) 0 :=
  ((G 0).analyticAt_bilinear _).comp (hf.prod hf)

theorem Relative.square_nonneg (h : Relative G f) (x : E) : 0 ≤ square G f x := by
  obtain ⟨κ,hκ,hp⟩ := h.positive
  exact (mul_nonneg hκ.le (sq_nonneg _)).trans (hp (f x))

theorem Relative.square_norm (h : Relative G f) :
    ∃ A > (0:ℝ), ∃ B > (0:ℝ),
    (∀ x, ‖f x‖ ≤ A*√(square G f x)) ∧ (∀ x, √(square G f x) ≤ B*‖f x‖) := by
  obtain ⟨κ,hκ,hp⟩ := h.positive
  have hk := Real.sqrt_pos.mpr hκ
  refine ⟨(√κ)⁻¹,inv_pos.mpr hk,√(‖G 0‖+1),by positivity,?_,?_⟩
  · intro x
    have ht := Real.sqrt_le_sqrt (hp (f x))
    rw [Real.sqrt_mul hκ.le,Real.sqrt_sq (norm_nonneg _)] at ht
    exact (le_inv_mul_iff₀ hk).mpr ht
  intro x
  have hu : square G f x ≤ (‖G 0‖+1)*‖f x‖^2 := by
    have he := (G 0).le_opNorm₂ (f x) (f x)
    rw [Real.norm_eq_abs] at he
    unfold square
    linarith only [he,le_abs_self (G 0 (f x) (f x)),sq_nonneg ‖f x‖]
  have ht := Real.sqrt_le_sqrt hu
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (norm_nonneg _)] at ht
  exact ht

variable [ProperSpace E]

theorem Relative.hasCenter_of_square (h : Relative G f)
    (q : ∀ r > (0:ℝ), ∃ s ∈ Ioc (0:ℝ) r,
      Nonempty (ControlledCone (closedBall (0:E) s) (fun x => √(square G f x))))
    {c θ : ℝ} (hc : 0 < c) (hθ : 1/2 ≤ θ) (hθ' : θ < 1)
    (hg : ∀ᶠ x in 𝓝 (0:E), 0 < square G f x →
      ∃ A : E →L[ℝ] ℝ, HasFDerivAt (square G f) A x ∧ c*(square G f x)^θ ≤ ‖A‖) :
    Nonempty (Center f) := by
  obtain ⟨A,hA,B,hB,ha,hb⟩ := h.square_norm
  have he : (fun x => (√(square G f x))^2) = square G f :=
    funext fun x => Real.sq_sqrt (h.square_nonneg x)
  refine h.hasCenter_of_equiv hA hB (fun x => Real.sqrt_nonneg (square G f x)) ha hb ?_ q
    (Descent.of_gradient (fun x => Real.sqrt_nonneg (square G f x)) hc hθ hθ' ?_)
  · filter_upwards [h.regular.eventually (by simp)] with x hx
    exact (((G 0).continuous.continuousAt.comp hx.continuousAt).clm_apply hx.continuousAt).sqrt
  · filter_upwards [hg] with x hx hpos
    obtain ⟨L,hl,hu⟩ := hx (Real.sqrt_pos.mp hpos)
    refine ⟨L,?_,?_⟩
    · rw [he]
      exact hl
    · rwa [Real.sq_sqrt (h.square_nonneg _)]

end UniqueCFT.Rigidity
end
