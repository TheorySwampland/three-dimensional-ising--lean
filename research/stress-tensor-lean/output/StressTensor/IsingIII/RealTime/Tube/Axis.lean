module

public import UniqueCFT.Conformal.Domain.Tube
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.MeanValue

/-! Operator norm holomorphy on an open time half-plane.
Cauchy estimates on vectors give a second-order remainder uniform on
the unit ball, so the strong derivative is an operator norm derivative. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Tube

open UniqueCFT.Diamond.Domain Filter Metric Asymptotics
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {z w : ℂ} {r : ℝ} {B : ℝ} {f : ℂ → E}

theorem im_le_dist (z w : ℂ) : z.im - w.im ≤ dist w z := by
  rw [dist_comm, Complex.dist_eq, ← Complex.sub_im]
  exact (le_abs_self _).trans (Complex.abs_im_le_norm _)

omit [CompleteSpace E] in
theorem upper_disk (hf : UpperBound f B) (hr : r ≤ z.im) :
    DiffContOnCl ℂ f (ball z r) := by
  constructor
  · refine hf.hol.mono fun y hy => show 0 < y.im from ?_
    linarith only [hr, (im_le_dist z y).trans_lt (mem_ball.mp hy)]
  · refine hf.cont.mono fun y hy => show 0 ≤ y.im from ?_
    linarith only [hr, (im_le_dist z y).trans (mem_closedBall.mp (closure_ball_subset_closedBall hy))]

theorem upper_analytic (hf : UpperBound f B) (hz : 0 < z.im) : AnalyticAt ℂ f z :=
  hf.hol.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_im) z hz

omit [CompleteSpace E] in
theorem upper_deriv (hf : UpperBound f B) (hz : 0 < z.im) :
    ‖deriv f z‖ ≤ B / z.im := by
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hz (upper_disk hf le_rfl)
    (fun y hy => hf.bound y ?_)
  linarith only [(im_le_dist z y).trans_eq (mem_sphere.mp hy)]

theorem upper_second (hf : UpperBound f B) (hr : 0 < r) (hrz : r ≤ z.im) :
    ‖deriv (deriv f) z‖ ≤ 2 * B / r^2 := by
  have hh := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hr
    (upper_disk hf hrz) (fun y hy => hf.bound y (by
      linarith only [hrz, (im_le_dist z y).trans_eq (mem_sphere.mp hy)]))
  simpa [iteratedDeriv_succ, Nat.factorial] using hh

theorem upper_remainder (hf : UpperBound f B) (hz : 0 < z.im)
    {u : ℂ} (hu : ‖u‖ ≤ z.im / 2) :
    ‖f (z+u) - f z - u • deriv f z‖ ≤ 2 * B / (z.im / 2)^2 * ‖u‖^2 := by
  let K := 2 * B / (z.im / 2)^2
  have hk : 0 ≤ K := by
    have hb := (norm_nonneg _).trans (hf.bound z hz.le)
    unfold K
    positivity
  have hs (w : ℂ) (hw : w ∈ closedBall z ‖u‖) : z.im / 2 ≤ w.im := by
    linarith only [hu, (im_le_dist z w).trans (mem_closedBall.mp hw)]
  have hm := mem_closedBall_self (x := z) (norm_nonneg u)
  have hw (w : ℂ) (hw : w ∈ closedBall z ‖u‖) :
      ‖deriv f w - deriv f z‖ ≤ K * ‖u‖ := by
    refine ((convex_closedBall z ‖u‖).norm_image_sub_le_of_norm_deriv_le
      (fun y hy => (upper_analytic hf ((half_pos hz).trans_le (hs y hy))).deriv.differentiableAt)
      (fun y hy => upper_second hf (half_pos hz) (hs y hy)) hm hw).trans ?_
    exact mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm, ← mem_closedBall]) hk
  have h : z+u ∈ closedBall z ‖u‖ := by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  have h' (w : ℂ) (hw : w ∈ closedBall z ‖u‖) :
      HasDerivWithinAt (fun v => f v - (v-z) • deriv f z)
        (deriv f w - deriv f z) (closedBall z ‖u‖) w := by
    have hd := (upper_analytic hf ((half_pos hz).trans_le (hs w hw))).differentiableAt
    simpa only [one_smul] using (hd.hasDerivAt.fun_sub
      (((hasDerivAt_id' w).sub_const z).smul_const (deriv f z))).hasDerivWithinAt
  have he := (convex_closedBall z ‖u‖).norm_image_sub_le_of_norm_hasDerivWithin_le h' hw hm h
  simp only [add_sub_cancel_left, sub_self, zero_smul, sub_zero] at he
  rw [sub_right_comm, pow_two ‖u‖, ← mul_assoc]
  exact he

variable (T : TubeAxis E)

def axisDerivative (hz : 0 < z.im) : E →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun x => deriv (fun w => T.act w x) z
      map_add' := fun x y => by
        simp only [map_add]
        exact ((upper_analytic (T.upper x) hz).differentiableAt.hasDerivAt.fun_add
          (upper_analytic (T.upper y) hz).differentiableAt.hasDerivAt).deriv
      map_smul' := fun c x => by
        simp only [map_smul, RingHom.id_apply]
        exact ((upper_analytic (T.upper x) hz).differentiableAt.hasDerivAt.const_smul c).deriv }
    z.im⁻¹ (fun x => (upper_deriv (T.upper x) hz).trans_eq (div_eq_inv_mul _ _))

theorem axis_hasDerivAt (hz : 0 < z.im) : HasDerivAt T.act (axisDerivative T hz) z := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine IsBigO.trans_isLittleO ?_ (isLittleO_pow_id (n := 2) (by decide))
  refine isBigO_iff.mpr ⟨2 / (z.im / 2)^2, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (half_pos hz)] with u hu
  have hu' : ‖u‖ ≤ z.im / 2 := by
    simpa only [Metric.mem_ball, dist_zero_right] using (Metric.mem_ball.mp hu).le
  rw [norm_pow]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  exact (upper_remainder (T.upper x) hz hu').trans_eq (by ring)

theorem axis_differentiableAt (hz : 0 < z.im) :
    DifferentiableAt ℂ T.act z := (axis_hasDerivAt T hz).differentiableAt

end StressTensor.IsingIII.RealTime.Tube
end
