module

public import UniqueCFT.Analysis.Rigidity.Velocity.Barrier
public import UniqueCFT.Analysis.Rigidity.Velocity.Arc
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-! Momentum tests obtained from a common vector field. In one dimension
the Euler field works simultaneously on the entire interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Filter Set Metric
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Set E} {F : E → ℝ} {C : ℝ}

theorem Barrier.of_field (V : E → E)
    (hs : ∀ x ∈ S, ‖V x‖ ≤ C*‖x‖)
    (hr : ∀ x ∈ S, ‖x‖^2/2 ≤ ⟪x,V x⟫)
    (hg : ∀ x ∈ S, 0 ≤ fderiv ℝ F x (V x))
    (hm : ∀ x ∈ S, ∀ y ∈ S, ‖y-x‖^2/2 ≤ ⟪y-x,V y-V x⟫) :
    Barrier S F C (fun x w => ⟪w,V x⟫) := by
  refine Barrier.of_mono (fun _ _ => inner_zero_left _) ?_ ?_ ?_ ?_
  · intro x hx y hy t ht
    rw [real_inner_smul_left,real_inner_smul_left]
    have h := mul_le_mul_of_nonneg_left (hm x hx y hy) ht
    rw [inner_sub_right] at h
    linarith only [h]
  · intro x hx w a ha
    rw [inner_add_left,real_inner_smul_left]
    linarith only [mul_le_mul_of_nonneg_left (hr x hx) ha]
  · intro x hx w b hb
    rw [inner_add_left,real_inner_smul_left,inner_gradient_left]
    exact le_add_of_nonneg_right (mul_nonneg hb (hg x hx))
  intro x hx u w
  rw [← inner_sub_left,real_inner_comm,mul_left_comm]
  exact (real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right (hs x hx) (norm_nonneg _)).trans_eq
      (by rw [mul_assoc,mul_left_comm]))

theorem Barrier.of_radial (hg : ∀ x ∈ S, 0 ≤ fderiv ℝ F x x) :
    Barrier S F 1 (fun x w => ⟪w,x⟫) := by
  apply Barrier.of_field id (fun _ _ => by simp) _ hg
  · intro x _ y _
    rw [id_eq,id_eq,real_inner_self_eq_norm_sq]
    exact half_le_self (sq_nonneg _)
  intro x _
  rw [id_eq,real_inner_self_eq_norm_sq]
  exact half_le_self (sq_nonneg _)

theorem scalar_momentum {f : ℝ → ℝ} (ha : AnalyticAt ℝ f 0) (hz : f 0 = 0)
    (hp : ∀ᶠ x in 𝓝 (0:ℝ), 0 ≤ f x) :
    ∃ r > (0:ℝ), Barrier (closedBall 0 r) f 1 (fun x w => ⟪w,x⟫) := by
  have he : ∀ᶠ x in 𝓝 (0:ℝ), 0 ≤ fderiv ℝ f x x := by
    filter_upwards [arc_scalar ha hz hp,hp] with x h hx
    rw [← mul_one x,← smul_eq_mul (a := x),map_smul,smul_eq_mul,smul_eq_mul,mul_one]
    change 0 ≤ x * deriv f x
    linarith only [h,hx]
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp he
  exact ⟨r,hr,Barrier.of_radial (fun x hx => h hx)⟩

end UniqueCFT.Rigidity.Velocity
end
