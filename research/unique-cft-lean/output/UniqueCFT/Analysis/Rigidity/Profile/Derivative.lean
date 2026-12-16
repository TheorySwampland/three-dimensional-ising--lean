module

public import UniqueCFT.Analysis.Rigidity.Profile.Annulus
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Differentiating the exact discrete scaling identity gives one
additional inverse power for the derivative of a radial coefficient. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Set Filter Metric
open scoped Topology

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {b : ℕ} {C : V ≃L[ℝ] V}
    {f : Grid ι → V} {x : Point ι}

namespace Scheme
variable (h : Scheme b (radial ι) C f)
include h

theorem derivative_scale (hx : 0 < ‖x‖) (n : ℕ) (u : Point ι) :
    (b:ℝ)^n • (fderiv ℝ (kernel b C f) ((b:ℝ)^n • x) u) =
      (C.toContinuousLinearMap^n) (fderiv ℝ (kernel b C f) x u) := by
  let U := (radial ι).region
  let K := kernel b C f
  let T : Point ι →L[ℝ] Point ι := (b:ℝ)^n • ContinuousLinearMap.id ℝ (Point ι)
  have hh (y) (hy : y ∈ U) : DifferentiableAt ℝ K y :=
    (h.smooth.contDiffAt ((radial ι).region_open.mem_nhds hy)).differentiableAt (by simp)
  have ht : T x ∈ U := by
    change 0 < ‖(b:ℝ)^n • x‖
    rw [norm_smul_of_nonneg (pow_nonneg (base_pos h.base).le _)]
    exact mul_pos (pow_pos (base_pos h.base) _) hx
  have hl := (hh (T x) ht).hasFDerivAt.comp x T.hasFDerivAt
  have hr := (C.toContinuousLinearMap^n).hasFDerivAt.comp x (hh x hx).hasFDerivAt
  have he : K ∘ T =ᶠ[𝓝 x] (C.toContinuousLinearMap^n) ∘ K :=
    ((radial ι).region_open.eventually_mem (show x ∈ U from hx)).mono fun y hy =>
      h.scale_iterate hy n
  have hu := DFunLike.congr_fun (hl.unique (hr.congr_of_eventuallyEq he)) u
  change fderiv ℝ K (T x) ((b:ℝ)^n • u) = _ at hu
  rw [map_smul] at hu
  exact hu

theorem derivative_bound (hx : 0 < ‖x‖) (n : ℕ) :
    ‖fderiv ℝ (kernel b C f) ((b:ℝ)^n • x)‖ ≤
      ‖C.toContinuousLinearMap^n‖ * ‖fderiv ℝ (kernel b C f) x‖ / (b:ℝ)^n := by
  have hp := pow_pos (base_pos h.base) n
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [div_mul_eq_mul_div,le_div_iff₀' hp,←norm_smul_of_nonneg hp.le,h.derivative_scale hx,
    mul_assoc]
  exact ((C.toContinuousLinearMap^n).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((fderiv ℝ (kernel b C f) x).le_opNorm _) (norm_nonneg _))

theorem base_bounds :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : Point ι, ‖y‖ ∈ Icc (1:ℝ) b →
      ‖kernel b C f y‖ ≤ K ∧ ‖fderiv ℝ (kernel b C f) y‖ ≤ K := by
  let S := {x : Point ι | ‖x‖ ∈ Icc (1:ℝ) b}
  have hc : IsCompact S := (isCompact_closedBall (0 : Point ι) b).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) (fun x hx => by
      rw [mem_closedBall,dist_zero_right]; exact hx.2)
  have hs : S ⊆ (radial ι).region :=
    fun _ hx => zero_lt_one.trans_le hx.1
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn (h.smooth.continuousOn.mono hs)
  obtain ⟨E,hE⟩ := hc.exists_bound_of_continuousOn
    ((h.smooth.continuousOn_fderiv_of_isOpen (radial ι).region_open (by simp)).mono hs)
  exact ⟨max |D| |E|,le_max_of_le_left (abs_nonneg _),fun y hy =>
    ⟨(hD _ hy).trans (le_max_of_le_left (le_abs_self _)),
      (hE _ hy).trans (le_max_of_le_right (le_abs_self _))⟩⟩

end Scheme
end UniqueCFT.Rigidity.Profile
end
