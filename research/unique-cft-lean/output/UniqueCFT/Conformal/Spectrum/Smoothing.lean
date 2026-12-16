module

public import UniqueCFT.Conformal.Spectrum.Vacuum
public import UniqueCFT.Conformal.Domain.Smooth
import Mathlib.Analysis.Complex.Liouville

/-! Every heated vector is smooth for the corresponding real translation
group. The disk tangent to the real axis gives the factorial energy
estimate with no loss of half the available radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum

open Complex Diamond.Domain Metric Set
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} (hU : PositiveSpectrum U)

theorem continuation_orbit {z : ℂ} (hz : 0 ≤ z.im) (x : E) (t : ℝ) :
    U.U t (continuation hU z x) = continuation hU (z+t) x := by
  rw [continuation_add_real hU hz, continuation_commute hU hz]

theorem continuation_smooth {z : ℂ} (hz : 0 < z.im) (x : E) :
    SmoothVector U (continuation hU z x) := by
  unfold SmoothVector
  simp_rw [continuation_orbit hU hz.le]
  apply contDiff_iff_contDiffAt.mpr
  intro t
  have ht : 0 < (z+t).im := by simpa using hz
  have han := (continuation_holomorphic hU x).analyticOnNhd
    (isOpen_lt continuous_const continuous_im) (z+t) ht
  have hc : ContDiffAt ℝ ∞ (fun s : ℝ => z + (s : ℂ)) t :=
    contDiffAt_const.add ofRealCLM.contDiff.contDiffAt
  exact (han.contDiffAt.restrict_scalars ℝ).comp t hc

theorem velocity_iterate {x : E} (hx : SmoothVector U x) (n : ℕ) :
    (velocity U)^[n] x = iteratedDeriv n (fun t => U.U t x) 0 := by
  induction n generalizing x with
  | zero => simp [U.zero]
  | succ n ih =>
    have he : deriv (fun t => U.U t x) = fun t => U.U t (velocity U x) := by
      funext t
      rw [(hasDerivAt_energy_at U hx.mem t).deriv, velocity, map_smul]
    rw [Function.iterate_succ_apply, ih hx.velocity_mem, iteratedDeriv_succ', he]

private theorem line_iterate {F : ℂ → E}
    (hF : DifferentiableOn ℂ F {w : ℂ | 0 < w.im}) {z : ℂ}
    (hz : 0 < z.im) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun s : ℝ => F (z+s)) t = iteratedDeriv n F (z+t) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have ha (m : ℕ) : AnalyticAt ℂ (iteratedDeriv m F) (z+t) := by
      have ht : 0 < (z+t).im := by simpa using hz
      induction m with
      | zero =>
        simpa using hF.analyticOnNhd (isOpen_lt continuous_const continuous_im) (z+t) ht
      | succ m ih' =>
        rw [iteratedDeriv_succ]
        exact ih'.deriv
    have hc : HasDerivAt (fun s : ℝ => z + (s : ℂ)) 1 t := by
      simpa using (ofRealCLM.hasDerivAt (x := t)).const_add z
    have he := (ha n).differentiableAt.hasDerivAt.scomp
      (h := fun s : ℝ => z + (s : ℂ)) t hc
    rw [iteratedDeriv_succ, iteratedDeriv_succ, funext ih]
    simpa only [Function.comp_def, one_smul] using he.deriv

private theorem vertical_disk {z : ℂ} (x : E) :
    DiffContOnCl ℂ (fun w => continuation hU w x) (ball z z.im) := by
  have he (w : ℂ) : z.im - w.im ≤ dist w z := by
    rw [dist_comm, Complex.dist_eq, ← sub_im]
    exact (le_abs_self _).trans (abs_im_le_norm _)
  constructor
  · refine (continuation_holomorphic hU x).mono fun w hw => ?_
    change 0 < w.im
    linarith [(he w).trans_lt (mem_ball.mp hw)]
  · refine (continuation_continuous hU x).mono fun w hw => ?_
    change 0 ≤ w.im
    linarith [(he w).trans (mem_closedBall.mp (closure_ball_subset_closedBall hw))]

theorem continuation_iterate_bound {z : ℂ} (hz : 0 < z.im) (x : E) (n : ℕ) :
    ‖(velocity U)^[n] (continuation hU z x)‖ ≤ n.factorial * ‖x‖ / z.im ^ n := by
  rw [velocity_iterate (continuation_smooth hU hz x)]
  simp_rw [continuation_orbit hU hz.le]
  rw [line_iterate (continuation_holomorphic hU x) hz n 0, ofReal_zero, add_zero]
  exact norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hz (vertical_disk hU x)
    (fun w _ => continuation_contract hU w x)

theorem smooth_heat {t : ℝ} (ht : 0 < t) (x : E) :
    SmoothVector U ((groupHeat hU).T t x) :=
  continuation_smooth hU (z := vertical t) (by simpa using ht) x

theorem heat_velocity_bound {t : ℝ} (ht : 0 < t) (x : E) (n : ℕ) :
    ‖(velocity U)^[n] ((groupHeat hU).T t x)‖ ≤ n.factorial * ‖x‖ / t ^ n := by
  simpa only [vertical_im] using! continuation_iterate_bound hU (z := vertical t)
    (by simpa using ht) x n

theorem heat_energy_bound {t : ℝ} (ht : 0 < t) (x : E) :
    ‖energy U ((groupHeat hU).T t x)‖ ≤ ‖x‖ / t := by
  simpa [velocity, norm_smul] using heat_velocity_bound hU ht x 1

end UniqueCFT.GNS.Spectrum
end
