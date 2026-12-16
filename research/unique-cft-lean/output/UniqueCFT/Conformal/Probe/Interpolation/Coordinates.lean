module

public import UniqueCFT.Conformal.Probe.Interpolation.Support
public import UniqueCFT.Conformal.Probe.Component
public import UniqueCFT.Observation.Collision.Channel

/-! The sup norm on particle positions is the one used by the lattice
sampler. The coordinates of the interpolation velocity supply exactly
the scalar speed and Lipschitz estimates of the collision argument. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open Set Observation.Collision

variable {I : Type*} [Fintype I]

/-- Standard coordinate vector in a real sup-norm chart. -/
def axis [DecidableEq I] (i : I) : I → ℝ := Pi.single i 1

theorem axis_norm_le [DecidableEq I] (i : I) : ‖axis i‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_
  intro j
  by_cases hj : j = i
  · subst j
    simp [axis]
  · simp [axis, hj]

theorem vector_axis [DecidableEq I] (x : I → ℝ) : vector axis x = x := by
  funext i
  rw [vector, Finset.sum_apply, Finset.sum_eq_single i]
  · simp [axis]
  · intro j _ hji
    simp [axis, hji.symm]
  · simp

namespace Interpolation

variable {U : Set (I → ℝ)} {f g : (I → ℝ) → (I → ℝ)}
    {A B : (I → ℝ) → (I → ℝ) →L[ℝ] (I → ℝ)}
    {H t : ℝ} {x : I → ℝ} (P : Interpolation U f g A B H)
include P

theorem speed (hE : Edge U f g H) (ht : t ∈ Icc (0 : ℝ) 1) (i : I) :
    Velocity (fun y => velocity U f g t y i) (2 * H) := by
  refine ⟨mul_nonneg zero_le_two P.nonneg, fun y => ?_, fun y z => ?_⟩
  · have h := (pi_norm_le_iff_of_nonneg P.nonneg).mp (P.velocity_bound t y) i
    rw [Real.norm_eq_abs] at h
    linarith [P.nonneg]
  · have hu := P.velocity_lipschitz hE ht y z
    rw [dist_eq_norm] at hu
    have hi := (pi_norm_le_iff_of_nonneg
      (mul_nonneg (mul_nonneg zero_le_two P.nonneg) dist_nonneg)).mp hu i
    exact hi

theorem measurable_speed (hE : Edge U f g H) (i : I) :
    Measurable (fun z : ℝ × (I → ℝ) => velocity U f g z.1 z.2 i) :=
  (measurable_pi_apply i).comp (P.velocity_continuous hE).measurable

theorem time_tangent [DecidableEq I] (hx : x ∈ U) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (line f g x) (vector axis (velocity U f g t (line f g x t))) t := by
  rw [vector_axis, P.velocity_at ht hx]
  exact line_time f g x t

end Interpolation
end UniqueCFT.Probe
end
