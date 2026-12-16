module

public import UniqueCFT.Analysis.Normal.Real
public import UniqueCFT.Analysis.Normal.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A scalar reading on the real slice of a bounded holomorphic map.
A fixed directional derivative is again a reading on a smaller ball,
and its forward difference error is controlled there. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.NormalFamily

open Filter Set Metric
open scoped Topology Classical

variable {X E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

structure Trace (L : X →L[ℝ] E) (x : X) (f : X → ℝ) (F : E → ℂ) (r M : ℝ) : Prop where
  analytic : AnalyticOnNhd ℂ F (ball (L x) r)
  bound : ∀ z ∈ ball (L x) r, ‖F z‖ ≤ M
  value : ∀ y ∈ ball x r, (F (L y)).re = f y

namespace Trace

variable {L : X →L[ℝ] E} {x y : X} {r M r' M' : ℝ}
    {f : X → ℝ} {F : E → ℂ} (h : Trace L x f F r M)

omit [IsScalarTower ℝ ℂ E] in
include h in
theorem mono (hr : r' ≤ r) (hm : M ≤ M') : Trace L x f F r' M' :=
  ⟨h.analytic.mono (ball_subset_ball hr),
    fun z hz => (h.bound z (ball_subset_ball hr hz)).trans hm,
    fun z hz => h.value z (ball_subset_ball hr hz)⟩

def direction (f : X → ℝ) (v y : X) := fderiv ℝ f y v

variable (hi : ∀ z, ‖L z‖ = ‖z‖)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
include hi in
theorem in_ball (hy : y ∈ ball x r) : L y ∈ ball (L x) r := by
  rwa [mem_ball_iff_norm,← map_sub,hi,← mem_ball_iff_norm]

include h hi in
theorem real (hy : y ∈ ball x r) (v : X) :
    direction f v y = (fderiv ℂ F (L y) (L v)).re := by
  have he : f =ᶠ[𝓝 y] Complex.reCLM ∘ F ∘ L := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    exact (h.value z hz).symm
  rw [direction,he.fderiv_eq,
    real_derivative L Complex.reCLM (h.analytic _ (in_ball hi hy)).differentiableAt]
  rfl

include h hi in
theorem differentiate (hr : 0 < r) (v : X) :
    Trace L x (direction f v) (fun z => fderiv ℂ F z (L v))
      (r/2) (4*M/r*‖v‖) := by
  refine ⟨fun z hz => ?_,?_,?_⟩
  · let A := ContinuousLinearMap.apply ℂ ℂ (L v)
    exact (A.analyticAt _).comp ((h.analytic z
      (ball_subset_ball (half_le_self hr.le) hz)).fderiv)
  · intro z hz
    have hs : ball z (r/2) ⊆ ball (L x) r := by
      intro u hu
      exact mem_ball.mpr ((dist_triangle _ _ _).trans_lt
        ((add_lt_add (mem_ball.mp hu) (mem_ball.mp hz)).trans_eq (add_halves r)))
    have hd := derivative_bound (half_pos hr) (h.analytic.mono hs).differentiableOn
      (fun u hu => h.bound _ (hs hu))
    rw [← hi]
    exact (fderiv ℂ F z).le_of_opNorm_le (hd.trans_eq (by ring)) _
  intro y hy
  exact (h.real hi (ball_subset_ball (half_le_self hr.le) hy) v).symm

include h hi in
theorem difference (hr : 0 < r) (hy : y ∈ ball x (r/2)) (v : X) {t : ℝ}
    (ht : t*‖v‖ < r/2) (hp : 0 < t) :
    |f (y+t • v) - f y - t*direction f v y| ≤ (16*M/r^2)*‖v‖^2*t^2 := by
  have hv : y+t • v ∈ ball y (r/2) := by
    rwa [mem_ball_iff_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
  have hs {a b c : X}
      (ha : a ∈ ball b (r/2)) (hb : b ∈ ball c (r/2)) : a ∈ ball c r :=
    mem_ball.mpr ((dist_triangle _ _ _).trans_lt
      ((add_lt_add (mem_ball.mp ha) (mem_ball.mp hb)).trans_eq (add_halves r)))
  have hu : ball (L y) (r/2) ⊆ ball (L x) r := by
    intro z hz
    exact mem_ball.mpr ((dist_triangle _ _ _).trans_lt
      ((add_lt_add (mem_ball.mp hz) (mem_ball.mp (in_ball hi hy))).trans_eq (add_halves r)))
  have he := quadratic (half_pos hr) (h.analytic.mono hu).differentiableOn
    (fun _ hz => h.bound _ (hu hz)) (in_ball hi hv)
  have hj := ball_subset_ball (half_le_self hr.le) hy
  rw [← h.value _ (hs hv hy),← h.value _ hj,h.real hi hj v]
  rw [map_add,map_smul,add_sub_cancel_left,
    show t • L v = (t:ℂ) • L v from (algebraMap_smul ℂ t (L v)).symm,
    map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,hi] at he
  rw [map_add,map_smul,show t • L v = (t:ℂ) • L v from (algebraMap_smul ℂ t (L v)).symm]
  have hh := (Complex.abs_re_le_norm _).trans he
  simp only [Complex.sub_re,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hh
  exact hh.trans_eq (by ring)

end Trace
end UniqueCFT.NormalFamily
end
