module

public import UniqueCFT.Conformal.Radial.Profile
public import UniqueCFT.Conformal.Radial.LineGeometry
public import UniqueCFT.Analysis.Quadrature.Local
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform line estimates for a periodic insertion. A small fixed
sphere is dilated from an eccentric center through the desired point.
Only positive semigroup times are needed in a neighborhood. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Set Filter Rigidity.Quadrature
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r d ρ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ)

def lineAction (d r s : ℝ) : Space μ →L[ℝ] Space μ :=
  ((fraction r s*r)^d)⁻¹ • S hs (-Real.log (fraction r s))

private theorem line_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → ℝ} {g : ℝ → X} (hf : ContDiffAt ℝ 4 f 0) (hg : ContDiffAt ℝ 4 g 0) :
    ContDiffAt ℝ 4 (fun s => f s • g s) 0 := hf.smul hg

theorem lineAction_smooth (ha : ContDiffOn ℝ 4 (S hs) (Ioi 0)) (hr : 0 < r) (d : ℝ) :
    ContDiffAt ℝ 4 (lineAction hs d r) 0 := by
  have hf : ContDiffAt ℝ 4 (fraction r) 0 := by unfold fraction; fun_prop
  have hp : 0 < fraction r 0 := by rw [fraction_zero hr]; norm_num
  have ht : 0 < -Real.log (fraction r 0) := neg_pos.mpr (Real.log_neg hp (by
    rw [fraction_zero hr]; norm_num))
  have hu : ContDiffAt ℝ 4 (fun s => (fraction r s*r)^d) 0 :=
    (hf.mul contDiffAt_const).rpow_const_of_ne (mul_pos hp hr).ne'
  have hv : ContDiffAt ℝ 4 (fun s => S hs (-Real.log (fraction r s))) 0 :=
    (ha.contDiffAt (Ioi_mem_nhds ht)).comp 0 (f := fun s => -Real.log (fraction r s))
      (hf.log hp.ne').neg
  exact line_smul (hu.inv (Real.rpow_pos_of_pos (mul_pos hp hr) d).ne') hv

namespace LocalFunctional

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : LocalFunctional μ F ρ) (hcf : IsConformalField μ Δ)

theorem along (hp : h.Periodic hμ) (ha : ContDiffOn ℝ 4 (S hcf.1) (Ioi 0))
    (hr : 0 < r) (hr' : 5*r ≤ ρ) (d : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Space μ, Mode hcf.1 d w →
      AlongAxes (h.profile hμ hcf.1 d r w) (C*‖w‖) := by
  obtain ⟨T,hT⟩ := h.bounded (2+6*r)
  refine ⟨‖T‖ * ‖iteratedDeriv 4 (lineAction hcf.1 d r) 0‖,by positivity,fun w hw => ?_⟩
  apply alongAxes_of_local (h.profile_periodic hμ hcf.1 hp hr d w)
    (lineAction_smooth hcf.1 ha hr d) (norm_nonneg T) (norm_nonneg w)
  intro x hx i
  let z := x+r • axis i
  let c := x-r • axis i
  let w' := (sphere μ).orthogonalProjectionOnto
    (unplace hμ hcf.1 z (5*r) (place hμ hcf.1 c r w.val))
  refine ⟨readAt hμ hcf.1 T z (5*r),w',readAt_norm _ _ _ _ _,?_,?_⟩
  · exact ((sphere μ).norm_orthogonalProjectionOnto_apply_le _).trans_eq
      (((unplace hμ hcf.1 z (5*r)).norm_map _).trans ((place hμ hcf.1 c r).norm_map w.val))
  filter_upwards [fraction_small hr] with s hs'
  have hR : 0 < 5*r := by positivity
  have hs₁ : r ≤ ρ := by linarith only [hr,hr']
  have hs₂ : fraction r s*r ≤ ρ := (mul_le_of_le_one_left hr.le hs'.2).trans hs₁
  have e := h.read_around hμ hcf hR hr' hr (seed_bound hr x i) hs'.1 hs'.2 w
  rw [line_location hr, h.readAt_eq hμ hcf.1 hT hR (center_bound hr hx i)] at e
  change h.profile hμ hcf.1 d r w (x+s • axis i) = _
  rw [← h.profile_eq hμ hcf hw hr hs₁ (mul_pos hs'.1 hr) hs₂,profile,e,
    lineAction,smul_apply,map_smul]

end LocalFunctional
end UniqueCFT.Radial
end
