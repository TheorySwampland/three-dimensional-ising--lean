module

public import UniqueCFT.Analysis.Normal.Estimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pointwise convergence and the uniform quadratic estimate give
convergence of every directional derivative. The filter may be an
ultrafilter extending the tails of the finite approximants. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.NormalFamily

open Set Filter Metric
open scoped Topology

variable {J E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {x : E} {r M : ℝ} {f : E → F}

theorem quotient_distance (hr : 0 < r) (hd : DifferentiableOn ℂ f (ball x r))
    (hb : ∀ z ∈ ball x r, ‖f z‖ ≤ M) (v : E) {t : ℝ} (ht : 0 < t)
    (hz : x + (t:ℂ) • v ∈ ball x r) :
    dist (fderiv ℂ f x v) ((t:ℂ)⁻¹ • (f (x+(t:ℂ) • v)-f x)) ≤
      4*M/r^2*t*‖v‖^2 := by
  have hh := quadratic hr hd hb hz
  rw [add_sub_cancel_left,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at hh
  have he : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [dist_comm,dist_eq_norm]
  have hu (y : F) : (t:ℂ)⁻¹ • y - fderiv ℂ f x v =
      (t:ℂ)⁻¹ • (y - (t:ℂ) • fderiv ℂ f x v) := by
    rw [smul_sub,inv_smul_smul₀ he]
  rw [hu,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  exact (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr ht.le)).trans_eq (by field_simp)

variable {l : Filter J} [l.NeBot] {Q : J → E → F}

theorem derivative_cauchy (hr : 0 < r) (hd : ∀ j, DifferentiableOn ℂ (Q j) (ball x r))
    (hb : ∀ j, ∀ z ∈ ball x r, ‖Q j z‖ ≤ M)
    (hf : ∀ z ∈ ball x r, Tendsto (fun j => Q j z) l (𝓝 (f z))) (v : E) :
    Cauchy (l.map (fun j => fderiv ℂ (Q j) x v)) := by
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε hε
  have hu : Tendsto (fun t : ℝ => x + (t:ℂ) • v) (𝓝[>] 0) (𝓝 x) := by
    have hh : Continuous (fun t : ℝ => x + (t:ℂ) • v) :=
      continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
    simpa only [Complex.ofReal_zero,zero_smul,add_zero] using
      (hh.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
  have hg : Tendsto (fun t : ℝ => 4*M/r^2*t*‖v‖^2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,zero_mul,id_eq] using
      ((((tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).const_mul (4*M/r^2)).mul_const (‖v‖^2))
  obtain ⟨t,ht,hz,hg'⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((hu.eventually (ball_mem_nhds _ hr)).and
      (hg.eventually_lt_const (show 0 < ε/4 by positivity)))).exists
  let z := x + (t:ℂ) • v
  let c := (t:ℂ)⁻¹ • (f z-f x)
  have hc := tendsto_const_nhds (x := (t:ℂ)⁻¹) |>.smul ((hf z hz).sub (hf x (mem_ball_self hr)))
  refine ⟨ball c (ε/2),?_,fun y hy z hz' => (dist_triangle_right _ _ c).trans_lt ?_⟩
  · rw [mem_map]
    filter_upwards [Metric.tendsto_nhds.mp hc (ε/4) (by positivity)] with j hj
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add
      ((quotient_distance hr (hd j) (hb j) v ht hz).trans_lt hg') hj).trans_eq
        (by ring : ε/4+ε/4 = ε/2))
  exact (add_lt_add (mem_ball.mp hy) (mem_ball.mp hz')).trans_eq (add_halves ε)

end UniqueCFT.NormalFamily
end
