module

public import UniqueCFT.Conformal.Radial.Product
public import UniqueCFT.Conformal.Radial.FactorMotion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Locality and a radius-independent exterior pairing for a single
normalized scalar state. The bound is uniform over its center. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Coupling Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d t r s : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {c : Point 2} {x : Ambient μ}

def Bounded (x : Ambient μ) : Prop := ∃ C : ℝ, ∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ C

theorem primaryState_inside (c : Point 2) (u : scalarLevel hμ hcf) (hr : 0 < r) :
    primaryState hμ hcf c u r ∈ localSpace μ (insideAt c r) :=
  Submodule.smul_mem _ _ (place_inside hμ hcf.1 c hr (below_inside μ u.val.val.property))

theorem primaryState_continuous (u : scalarLevel hμ hcf) (r : ℝ) :
    Continuous (fun c => primaryState hμ hcf c u r) :=
  (place_continuous hμ hcf.1 r u.val.val.val).const_smul ((r^3)⁻¹)

theorem primaryState_bound (u : scalarLevel hμ hcf) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : Point 2, ∀ᵐ ω ∂μ.toMeasure, |primaryState hμ hcf c u r ω| ≤ C := by
  obtain ⟨C,hC,h⟩ := mode_bound hμ hcf.1 3
  have hu := h _ (scalar_primary hμ hcf u).mode
  unfold Essential at hu
  refine ⟨|(r^3)⁻¹| * (C * ‖u.val.val‖),by positivity,fun c => ?_⟩
  let y := move hcf.1 (-Real.log r) u.val.val.val
  have hy : ∀ᵐ ω ∂μ.toMeasure, |y ω| ≤ C * ‖u.val.val‖ := by
    filter_upwards [move_ae hcf.1 (-Real.log r) u.val.val.val,
      (sample_preserving hcf.1 (-Real.log r)).quasiMeasurePreserving.ae hu] with ω he hω
    unfold y
    rw [he]
    exact hω
  filter_upwards [Lp.coeFn_smul ((r^3)⁻¹) (shiftLp hμ c y),shift_ae hμ c y,
    (shift_preserving hμ c).quasiMeasurePreserving.ae hy] with ω he hv hω
  change |((r^3)⁻¹ • shiftLp hμ c y) ω| ≤ _
  rw [he,Pi.smul_apply,hv,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)

theorem primaryState_bounded (c : Point 2) (u : scalarLevel hμ hcf) (r : ℝ) :
    Bounded (primaryState hμ hcf c u r) := by
  obtain ⟨_,_,h⟩ := primaryState_bound hμ hcf u r
  exact ⟨_,h c⟩

include hμ in
theorem mode_exterior {w : Space μ} (hw : Mode hcf.1 d w)
    (ht : 0 ≤ t) (hx : x ∈ localSpace μ (outside 1)) :
    ⟪move hcf.1 t w.val,x⟫ = Real.exp (-t*d) * ⟪w.val,x⟫ := by
  have h : (sphere μ).starProjection (move hcf.1 t w.val) =
      Real.exp (-t*d) • w.val := congrArg Subtype.val (hw t ht)
  rw [separation hμ hcf _ (inward hcf.1 ht (below_inside μ w.property)) _ hx,h]
  refine (real_inner_smul_left w.val ((sphere μ).starProjection x) (Real.exp (-t*d))).trans ?_
  rw [← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr w.property]

theorem primaryState_pair_le (u : scalarLevel hμ hcf)
    (hr : 0 < r) (hb : r ≤ s) (hx : x ∈ localSpace μ (outsideAt c s)) :
    ⟪primaryState hμ hcf c u r,x⟫ = ⟪primaryState hμ hcf c u s,x⟫ := by
  have hs := hr.trans_le hb
  have hq := div_pos hr hs
  have ht := neg_nonneg.mpr (Real.log_nonpos hq.le ((div_le_one hs).mpr hb))
  have hh := mode_exterior hμ hcf (scalar_primary hμ hcf u).mode ht
    (unplace_outside hμ hcf.1 hs hx)
  rw [neg_neg,← Real.rpow_def_of_pos hq,show (r/s)^(3:ℝ) = (r/s)^(3:ℕ) by
    simp] at hh
  rw [← (place hμ hcf.1 c s).inner_map_map,place_unplace,place_move hμ hcf.1 hs hq,
    mul_div_cancel₀ r hs.ne',← (place hμ hcf.1 c s).inner_map_map u.val.val.val,place_unplace] at hh
  refine (real_inner_smul_left (place hμ hcf.1 c r u.val.val.val) x ((r^3)⁻¹)).trans ?_
  refine Eq.trans ?_ (real_inner_smul_left (place hμ hcf.1 c s u.val.val.val) x ((s^3)⁻¹)).symm
  rw [hh,← mul_assoc]
  congr 1
  field_simp

theorem primaryState_pair (u : scalarLevel hμ hcf)
    (hr : 0 < r) (hs : 0 < s) (hx : x ∈ localSpace μ (outsideAt c (max r s))) :
    ⟪primaryState hμ hcf c u r,x⟫ = ⟪primaryState hμ hcf c u s,x⟫ :=
  (primaryState_pair_le hμ hcf u hr (le_max_left _ _) hx).trans
    (primaryState_pair_le hμ hcf u hs (le_max_right _ _) hx).symm

end UniqueCFT.Radial
end
