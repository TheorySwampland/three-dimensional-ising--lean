module

public import UniqueCFT.Conformal.Diamond.Slope
import Mathlib.Tactic.Module

/-! Centering the vertical diamond recovers the same time coefficient
at every large radius. A spatially displaced family then tends to a
right wedge, identifying the mixed component of the alternating form. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation Filter
open scoped Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A vertical diamond with center x and radius R. -/
def centered (K : Point 2 → Point 2 → E) (R : ℝ) (x : Point 2) : E :=
  K (x - R • time) ((2 * R) • time)

variable {U : Set (Point 2)} {L : ℝ} {K : Point 2 → Point 2 → E}
    {D : E} {P : Point 2 →ₗ[ℝ] E} {Q : Point 2 →ₗ[ℝ] (Point 2 → E)}
    {A : Point 2 →ₗ[ℝ] Point 2 →ₗ[ℝ] E}

private theorem time_shift (hA : ∀ a, A a a = 0)
    (hq : ∀ a x, Q a x = Q a 0 + polynomial D P a x + A a x)
    (x : Point 2) (R : ℝ) :
    Q time (x - R • time) = Q time x + R • D - R • P x + (R^2/2) • P time := by
  have hm : minkowski (x - R • time) (x - R • time) =
      minkowski x x - 2 * R * x 0 + R ^ 2 := by
    simp only [minkowski, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, time]
    norm_num
    ring
  rw [hq time (x - R • time), hq time x]
  simp only [polynomial_apply, hm, minkowski_time, map_sub, map_smul, hA, smul_zero,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, time_zero]
  module

/-- The unknown mixed form cancels in a purely vertical shift. -/
theorem Endpoint.centered_eq (he : Endpoint U L K D P Q) (hu : U ∈ 𝓝 time)
    (x : Point 2) {R : ℝ} (hr : 0 < R) (hL : L < 2 * R) :
    centered K R x = (R/2) • P time - R⁻¹ • Q time x := by
  obtain ⟨A, hA, hq⟩ := he.decomposition hu
  have hh := (he (x - R • time) time (mem_of_mem_nhds hu) (by simp)
    (2 * R) (by positivity) hL).1
  rw [centered, hh, time_shift hA hq, map_sub, map_smul]
  match_scalars <;> field_simp <;> ring

/-- Recover the slope at the center from any sufficiently large radius. -/
theorem Endpoint.slope_eq (he : Endpoint U L K D P Q) (hu : U ∈ 𝓝 time)
    (x : Point 2) {R : ℝ} (hr : 0 < R) (hL : L < 2 * R) :
    Q time x = (R^2/2) • P time - R • centered K R x := by
  rw [he.centered_eq hu x hr hL, smul_sub, smul_inv_smul₀ hr.ne']
  module

private theorem space_shift (hq : ∀ a x, Q a x = Q a 0 + polynomial D P a x + A a x)
    (j : Fin 2) (R : ℝ) :
    Q time (R • space j) = Q time 0 + (R^2/2) • P time + R • A time (space j) := by
  rw [hq]
  simp only [polynomial_apply, minkowski_time, Pi.smul_apply, smul_eq_mul, space_zero,
    map_smul, minkowski_diag_smul, minkowski_space, mul_zero, zero_smul]
  module

variable [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- Large diamonds with a fixed tangent face determine the coefficient
of the corresponding boost. No derivative of the wedge limit is needed. -/
theorem Endpoint.boost_eq (he : Endpoint U L K D P Q) (hu : U ∈ 𝓝 time)
    (hq : ∀ a x, Q a x = Q a 0 + polynomial D P a x + A a x)
    (j : Fin 2) {B : E}
    (hb : Tendsto (fun R : ℝ => centered K R (R • space j)) atTop (𝓝 B)) :
    A time (space j) = -B := by
  have hv : Tendsto (fun R : ℝ => -(A time (space j)) - R⁻¹ • Q time 0)
      atTop (𝓝 (-(A time (space j)))) := by
    simpa using ((show Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) from
      tendsto_inv_atTop_zero).smul_const (Q time 0)).const_sub (-(A time (space j)))
  suffices h : B = -(A time (space j)) by rw [h, neg_neg]
  refine tendsto_nhds_unique hb (hv.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop L] with R hr hl
  rw [he.centered_eq hu _ hr (by linarith), space_shift hq]
  match_scalars <;> field_simp
  ring

end UniqueCFT.Diamond
end
