module

public import UniqueCFT.Analysis.Rigidity.Velocity.IncrementFinite
public import UniqueCFT.Analysis.Rigidity.Chain.MildSpeed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The radius and upper slope may depend on the observable and
dimension. A strictly positive lower slope suffices after a single
rescaling of all velocities. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Increment

open Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {S : Set E} {L m t : ℝ}

theorem scale {x y u v : E} (h : Increment L m x y u v) (ht : 0 ≤ t) :
    Increment (t*L) (t*m) x y (t • u) (t • v) := by
  rw [Increment,← smul_sub,mul_smul,← smul_sub,norm_smul_of_nonneg ht,
    ←mul_sub,mul_assoc]
  exact mul_le_mul_of_nonneg_left h ht

theorem of_field (h₀ : 0 ∈ S) (hm : 0 < m)
    (h : ∃ V : E → E, V 0 = 0 ∧
      (∀ x ∈ S, ∀ y ∈ S, Increment L m x y (V x) (V y)) ∧
      ∀ x ∈ S, 0 ≤ fderiv ℝ F x (V x)) :
    ∃ C > (0:ℝ), Chain.MildSpeed S F C := by
  obtain ⟨V,hz,hi,hf⟩ := h
  have hp : 0 < m⁻¹*max 1 L := mul_pos (inv_pos.mpr hm)
    (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨2*(m⁻¹*max 1 L),by positivity,
    mild (V := fun x => m⁻¹ • V x) h₀ hp.le (m := m⁻¹*m) ?_ ?_ ?_ ?_⟩
  · rw [inv_mul_cancel₀ hm.ne']
    norm_num
  · rw [hz,smul_zero]
  · exact fun x hx y hy =>
      ((hi x hx y hy).raise (le_max_right _ _)).scale (inv_pos.mpr hm).le
  intro x hx
  rw [map_smul,smul_eq_mul]
  exact mul_nonneg (inv_pos.mpr hm).le (hf x hx)

theorem of_tests [FiniteDimensional ℝ E] (h₀ : 0 ∈ S) (hm : 0 < m)
    (h : FiniteTests F S L m) :
    ∃ C > (0:ℝ), Chain.MildSpeed S F C :=
  of_field h₀ hm (of_finite h₀ h)

theorem analytic_motion (h : ∀ (d : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ),
    AnalyticAt ℝ F 0 → F 0 = 0 → (∀ x, 0 ≤ F x) →
    ∃ L m r : ℝ, 0 < m ∧ 0 < r ∧ FiniteTests F (closedBall 0 r) L m) :
    Chain.AnalyticMotion := by
  intro d F hF hz hn
  obtain ⟨L,m,r,hm,hr,ht⟩ := h d F hF hz hn
  obtain ⟨C,hC,hv⟩ := of_tests (mem_closedBall_self hr.le) hm ht
  exact ⟨C,hC,r,hr,hv⟩

end UniqueCFT.Rigidity.Velocity.Increment
end
