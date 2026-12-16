module

public import UniqueCFT.Conformal.Diamond.Center
import Mathlib.Tactic.Module

/-! Translation polynomial for the vertical diamond generator. This
argument is pointwise on the common domain, hence also valid for vector
readings where the difference of generators need not be closed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation Filter
open scoped Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {U : Set (Point 2)} {L : ℝ} {K : Point 2 → Point 2 → E}
    {D : E} {P : Point 2 →ₗ[ℝ] E} {Q : Point 2 →ₗ[ℝ] (Point 2 → E)}
    {B : Fin 2 → E}

/-- The wedge readings are strong limits only along two translated
one-parameter families. -/
def WedgeLimit (K : Point 2 → Point 2 → E) (B : Fin 2 → E) : Prop :=
  ∀ j, Tendsto (fun R : ℝ => centered K R (R • space j)) atTop (𝓝 (B j))

/-- Translation of the time component of the generator, with the
normalization H = P(time). -/
theorem Endpoint.translation (he : Endpoint U L K D P Q) (hu : U ∈ 𝓝 time)
    (hw : WedgeLimit K B) (x : Point 2) :
    Q time x = Q time 0 - x 0 • D + x 0 • P x - (minkowski x x / 2) • P time -
      x 1 • B 0 - x 2 • B 1 := by
  obtain ⟨A, hA, hq⟩ := he.decomposition hu
  have ha : A time x = -(x 1 • B 0) - x 2 • B 1 := by
    have hh := congrArg (A time) (point_decomposition x)
    simp only [map_add, map_smul, hA, smul_zero, he.boost_eq hu hq 0 (hw 0),
      he.boost_eq hu hq 1 (hw 1)] at hh
    rw [hh]
    module
  rw [hq, ha, polynomial_apply, minkowski_time]
  module

/-- The translated-back formula used to act on moved field windows. -/
theorem Endpoint.pullback (he : Endpoint U L K D P Q) (hu : U ∈ 𝓝 time)
    (hw : WedgeLimit K B) (x : Point 2) :
    Q time (-x) = Q time 0 + x 0 • D + x 0 • P x -
      (minkowski x x / 2) • P time + x 1 • B 0 + x 2 • B 1 := by
  have hm : minkowski (-x) (-x) = minkowski x x := by simp [minkowski]
  rw [he.translation hu hw, hm, map_neg]
  simp only [Pi.neg_apply]
  module

/-- The translated diamond is computed entirely from fixed-radius
values, translations, dilations and the two wedge limits. -/
theorem Endpoint.centered_translation (he : Endpoint U L K D P Q) (hu : U ∈ 𝓝 time)
    (hw : WedgeLimit K B) (x : Point 2) {R : ℝ} (hr : 0 < R) (hL : L < 2 * R) :
    centered K R x = centered K R 0 + R⁻¹ • (x 0 • D - x 0 • P x +
      (minkowski x x / 2) • P time + x 1 • B 0 + x 2 • B 1) := by
  rw [he.centered_eq hu _ hr hL, he.centered_eq hu _ hr hL, he.translation hu hw x]
  module

end UniqueCFT.Diamond
end
