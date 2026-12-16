module

public import UniqueCFT.Conformal.Cap.Wedge
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The first moments of the two null translation generators on the
whole physical energy domain. Direction continuity follows from the
spacetime energy estimate and real linearity of the generators. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Cap

open QFTInfra.Foundation QFTInfra.WightmanAxiom GNS.Spectrum Diamond.Domain
open Geometry.Cone Filter MeasureTheory
open scoped Topology InnerProductSpace Real

variable {R : WightmanFamily 2} {ξ : GNS.space R}

def rayEnergy {R : WightmanFamily 2} (ξ : GNS.space R) (θ : ℝ) :=
  (⟪ξ,energy (GNS.timeGroup R (ray θ)) ξ⟫_ℂ).re

theorem continuous_direction_energy (hx : ξ ∈ (GNS.timeGroup R Diamond.time).generatorDomain) :
    Continuous (fun v : Point 2 => energy (GNS.timeGroup R v) ξ) := by
  let P (v : Point 2) := energy (GNS.timeGroup R v) ξ
  apply continuous_iff_continuousAt.mpr
  intro x
  have he (v : Point 2) : P v - P x = P (v-x) := by
    have h := (add_direction R (spacetime_control R (v-x) hx).1
      (spacetime_control R x hx).1).2
    rw [sub_add_cancel] at h
    exact sub_eq_iff_eq_add.mpr h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hc : Continuous (fun v : Point 2 => speed (v-x) * ‖P Diamond.time‖) := by
    unfold speed
    fun_prop
  refine squeeze_zero (fun _ => norm_nonneg _) (g := fun v => speed (v-x) * ‖P Diamond.time‖)
    (fun v => ?_) ?_
  · change ‖P v - P x‖ ≤ _
    rw [he]
    exact (spacetime_control R _ hx).2
  · simpa [speed] using hc.tendsto x

theorem continuous_ray_energy (hx : ξ ∈ (GNS.timeGroup R Diamond.time).generatorDomain) :
    Continuous (rayEnergy ξ) := by
  have hr : Continuous ray := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [ray] <;> fun_prop
  exact Complex.continuous_re.comp ((innerSL ℂ ξ).continuous.comp
    ((continuous_direction_energy hx).comp hr))

theorem ray_energy_mean (hx : ξ ∈ (GNS.timeGroup R Diamond.time).generatorDomain) (a : ℝ) :
    Integrable (fun θ => rayEnergy ξ (θ+a)) turn ∧
      mean (fun θ => rayEnergy ξ (θ+a)) =
        (⟪ξ,energy (GNS.timeGroup R Diamond.time) ξ⟫_ℂ).re/2 := by
  refine antipodal_mean ((continuous_ray_energy hx).comp (continuous_id.add_const a)) ?_ ?_
  · intro θ
    dsimp only
    rw [show θ+2*π+a = θ+a+2*π by ring]
    simp [rayEnergy,ray,Real.cos_add_two_pi,Real.sin_add_two_pi]
  · intro θ
    have hh := (add_direction R (spacetime_control R (ray (θ+a)) hx).1
      (spacetime_control R (ray (θ+a+π)) hx).1).2
    rw [ray_add] at hh
    rw [show θ+π+a = θ+a+π by ring,hh,inner_add_right,Complex.add_re]
    rfl

end UniqueCFT.Cap
end
