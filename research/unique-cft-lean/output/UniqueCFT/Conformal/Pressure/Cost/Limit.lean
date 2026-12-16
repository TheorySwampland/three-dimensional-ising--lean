module

public import UniqueCFT.Conformal.Pressure.Cost.Heat
public import UniqueCFT.Entropy.TubeConcavity
import Mathlib.Tactic.Linarith

/-!
# Energy as a monotone difference quotient

The heat loss is nonnegative and midpoint concave by the square norm
of a difference of two heat vectors. Its decreasing secant slopes
converge to the energy, including infinite energy.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Diamond.Domain Geometry.Wedge Filter Set
open scoped ENNReal Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : TubeAxis H} {U : Flow (Motion H)}

def loss (A : TubeAxis H) (x : H) (u : ℝ) :=
  ‖x‖^2 - (⟪x, heat A u x⟫_ℂ).re

def rate (A : TubeAxis H) (x : H) (u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (loss A x u / u)

theorem rate_le_cost (A : TubeAxis H) (x : H) {u : ℝ} (hu : 0 < u) :
    rate A x u ≤ cost A x :=
  le_iSup_of_le u (le_iSup_of_le hu le_rfl)

variable (h : ∀ t : ℝ, ∀ x, A.act t x = U t x)
include h

theorem loss_double (x : H) {u : ℝ} (hu : 0 ≤ u) :
    loss A x (u+u) = ‖x‖^2 - ‖heat A u x‖^2 := by
  rw [loss, heat_add h hu hu, heat_inner h hu]
  exact congrArg (‖x‖^2 - ·) (inner_self_eq_norm_sq (𝕜 := ℂ) _)

theorem loss_nonneg (x : H) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ loss A x u := by
  have hh := div_nonneg hu zero_le_two
  have he := loss_double h x hh
  rw [add_halves] at he
  rw [he]
  exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (heat_contract hh x) _)

theorem loss_zero (x : H) : loss A x 0 = 0 := by
  simpa only [add_zero, heat_zero h, sub_self] using loss_double h x (le_refl (0 : ℝ))

theorem loss_concave (x : H) : ConcaveOn ℝ (Ici 0) (loss A x) := by
  apply Sweep.concaveOn_of_midpoint_nonneg (convex_Ici _) (fun _ hu => loss_nonneg h x hu)
  intro u hu v hv
  have hp : 0 ≤ u/2 := div_nonneg hu zero_le_two
  have hq : 0 ≤ v/2 := div_nonneg hv zero_le_two
  have h₁ := loss_double h x hp
  have h₂ := loss_double h x hq
  rw [add_halves] at h₁ h₂
  rw [h₁, h₂, add_div, loss, heat_add h hp hq, heat_inner h hp]
  have hn := sq_nonneg ‖heat A (u/2) x - heat A (v/2) x‖
  rw [norm_sub_sq (𝕜 := ℂ)] at hn
  change 0 ≤ ‖heat A (u/2) x‖^2 -
    2 * (⟪heat A (u/2) x, heat A (v/2) x⟫_ℂ).re + ‖heat A (v/2) x‖^2 at hn
  linarith only [hn]

theorem rate_anti (x : H) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    rate A x v ≤ rate A x u := by
  have he := ConcaveArm.slope_le (loss_concave h x) (le_refl 0) hu
    (hu.trans_le huv) (le_refl 0) huv
  rw [slope_def_field, slope_def_field, loss_zero h, sub_zero, sub_zero, sub_zero,
    sub_zero] at he
  exact ENNReal.ofReal_le_ofReal he

theorem cost_tendsto (x : H) :
    Tendsto (fun u => ENNReal.ofReal ((‖x‖^2 - (⟪x,A.act (vertical u) x⟫_ℂ).re) / u))
      (𝓝[>] 0) (𝓝 (cost A x)) := by
  change Tendsto (rate A x) _ _
  apply tendsto_order.mpr
  constructor
  · intro b hb
    unfold cost at hb
    obtain ⟨u, hu⟩ := lt_iSup_iff.mp hb
    obtain ⟨hp, he⟩ := lt_iSup_iff.mp hu
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hp)] with v hv ht
    exact he.trans_le (rate_anti h x hv ht.le)
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (rate_le_cost A x hu).trans_lt hb

theorem rate_tendsto (x : H) : Tendsto (rate A x) (𝓝[>] 0) (𝓝 (cost A x)) :=
  cost_tendsto h x

end UniqueCFT.Entropy.Pressure
end
