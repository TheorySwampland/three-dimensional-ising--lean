module

public import UniqueCFT.Conformal.Probe.Interpolation.Coordinates
public import UniqueCFT.Conformal.Probe.Interpolation.Motion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Interior regularity of a lattice kernel along the straight patch
motion. Only a boundedness and a first-difference estimate at positive
separation are needed. The constants may depend on that separation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open Set Metric MeasureTheory Observation.Collision

/-- A Lipschitz estimate allowing an additional mesh step. -/
structure KernelModulus {X : Type*} [NormedAddCommGroup X] {n : ℕ}
    (V : Set X) (r C h : ℝ) (F : (Fin n → X) → ℝ) : Prop where
  nonneg : 0 ≤ C
  bounded : ∀ x ∈ safe V n r, |F x| ≤ C
  change : ∀ x ∈ safe V n r, ∀ y ∈ safe V n r,
    |F x - F y| ≤ C * (dist x y + h)

variable {I : Type*} [Fintype I] [DecidableEq I]
  {D U : Set (I → ℝ)} {f g : (I → ℝ) → (I → ℝ)}
  {A B : (I → ℝ) → (I → ℝ) →L[ℝ] (I → ℝ)}
  {H r C h : ℝ} {n : ℕ}

namespace Patch

variable (P : Patch D U f g A B H)
include P

theorem regular {μ : Measure (Fin n → I → ℝ)} {F : (Fin n → I → ℝ) → ℝ}
    (hr : 0 < r) (hh : 0 < h) (hhr : h ≤ r / 32)
    (hi : LocallyIntegrable F μ) (hm : KernelModulus (f '' U) (r / 8) C h F)
    {x : Fin n → I → ℝ} (hx : x ∈ safe U n r) :
    Interior μ (axes axis) (rates (velocity U f g)) F
      (positions (line f g) x) (2 * C + 2 * H) (r / 32) h := by
  let α := positions (line f g) x
  have hx' (i : Fin n) := safe_subset hr hx i (mem_univ _)
  have hC := hm.nonneg
  have hH := P.interpolation.nonneg
  have hsafe (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (y : Fin n → I → ℝ) (hy : dist y (α t) ≤ r / 16) : y ∈ safe (f '' U) n (r / 8) := by
    have hu := safe_of_close (show 0 < r / 4 by positivity) (P.forward_safe ht hr hx)
      (y := y) (by change dist y (α t) ≤ r / 4 / 4; linarith)
    rwa [show r / 4 / 2 = r / 8 by ring] at hu
  have hend (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (y : Fin n → I → ℝ) (hy : y ∈ ball (α t) (r / 32)) :
      |F y - F (α t)| ≤ (2*C + 2*H) * (dist y (α t) + h) := by
    have hy' := mem_ball.mp hy
    refine (hm.change _ (hsafe _ ht y (by linarith)) _
      (hsafe _ ht (α t) (by rw [dist_self]; positivity))).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine ⟨hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hend 0 (left_mem_Icc.mpr zero_le_one), hend 1 (right_mem_Icc.mpr zero_le_one)⟩
  · intro t ht
    exact positions_derivative (fun i => P.inner.time_tangent (hx' i) ht)
  · have he : EqOn (fun t => vector (axes axis) (rates (velocity U f g) t (α t)))
        (fun _ i => g (x i) - f (x i)) (Icc (0 : ℝ) 1) := by
      intro t ht
      dsimp only
      rw [vector_axes]
      funext i
      rw [vector_axis]
      exact P.inner.velocity_at ht (hx' i)
    exact continuousOn_const.congr he
  · intro t ht k
    have hu := P.inner.measurable_speed P.edge k.1
    have hmap : Measurable (fun y : Fin n → I → ℝ => (t, y k.2)) :=
      measurable_const.prodMk (measurable_pi_apply _)
    exact hu.comp hmap
  · intro t ht y hy
    have hdy : dist y (α t) ≤ r / 32 := mem_closedBall.mp hy
    exact (hm.bounded y (hsafe _ ht y (by linarith))).trans (by linarith)
  · intro t ht k
    exact ((P.inner.speed P.edge ht k.1).bound _).trans (by linarith)
  · intro t ht k y _
    have hu : dist (α t k.2) (y k.2) ≤ dist y (α t) := by
      rw [dist_comm (α t k.2)]
      exact (dist_pi_le_iff dist_nonneg).mp le_rfl k.2
    exact ((P.inner.speed P.edge ht k.1).diff _ _).trans
      (mul_le_mul (by linarith) hu dist_nonneg (by positivity))
  · intro t ht k y hy
    let a : Fin n → I → ℝ := axes axis k
    have hstep : ‖h • a‖ ≤ h := by
      rw [norm_smul, Real.norm_of_nonneg hh.le]
      exact mul_le_of_le_one_right hh.le (axes_norm_le axis axis_norm_le k)
    have hplus : dist (y + h • a) y ≤ h := by
      rwa [dist_eq_norm, add_sub_cancel_left]
    have hminus : dist (y - h • a) y ≤ h := by
      rwa [dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg]
    have hy' : dist y (α t) < r / 32 := mem_ball.mp hy
    have hp := hsafe t ht (y + h • a) ((dist_triangle _ y _).trans (by linarith))
    have hq := hsafe t ht (y - h • a) ((dist_triangle _ y _).trans (by linarith))
    have hdist : dist (y + h • a) (y - h • a) ≤ 2*h :=
      (dist_triangle_right _ _ y).trans (by linarith)
    change |centered h a F y| ≤ _
    rw [centered, abs_div, abs_of_pos (by positivity : 0 < 2*h),
      div_le_iff₀ (by positivity)]
    refine (hm.change _ hp _ hq).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hdist hC]

end Patch
end UniqueCFT.Probe
end
