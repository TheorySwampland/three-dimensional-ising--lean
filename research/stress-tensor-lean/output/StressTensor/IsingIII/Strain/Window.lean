module

public import StressTensor.Bump.Main
public import StressTensor.Shear.Fusion.Probe
import StressTensor.Shear.Cube
import UniqueCFT.Analysis.HarmonicProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A unit-mass radial window and its opposite translate. Transporting
the pair changes their separation from one to s and preserves mass. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Strain

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Shear.Fusion (transport transport_apply)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology

variable {ρ s : ℝ} {e x y : Point 2}

def offset (e : Point 2) : Point 2 := (2 : ℝ)⁻¹ • e

def window (ρ : ℝ) (e : Point 2) : RealTest := Bump.centered ρ (offset e)

theorem offset_sub (e : Point 2) : offset e - offset (-e) = e := by
  rw [offset, offset, smul_neg, sub_neg_eq_add, ← add_smul]
  norm_num

theorem window_unit (hρ : 0 < ρ) (e : Point 2) :
    IsUnitBumpAt (window ρ e) (offset e) ρ :=
  Bump.centered_unit hρ _

theorem window_nonzero (hρ : 0 < ρ) (e : Point 2) : ∃ x, window ρ e x ≠ 0 := by
  by_contra! h
  have hm := (window_unit hρ e).mass
  simp only [h, integral_zero, zero_ne_one] at hm

/-- The same fixed profile is used at every center and positive scale. -/
theorem transport_window (p : Point 2) (hs : 0 < s) (hρ : 0 < ρ) (e : Point 2) :
    transport p hs (window ρ e) = Bump.centered (s * ρ) (p + s • offset e) := by
  apply SchwartzMap.ext
  intro z
  rw [transport_apply, window, Bump.centered_apply, Bump.centered_apply,
    Bump.scale_mul hs hρ, sub_add_eq_sub_sub, smul_sub s⁻¹ (z - p),
    inv_smul_smul₀ hs.ne', inv_pow]

theorem transport_window_unit (p : Point 2) (hs : 0 < s) (hρ : 0 < ρ) (e : Point 2) :
    IsUnitBumpAt (transport p hs (window ρ e)) (p + s • offset e) (s * ρ) := by
  rw [transport_window p hs hρ e]
  exact Bump.centered_unit (mul_pos hs hρ) _

theorem window_distance (hρ : 0 < ρ) (hx : x ∈ tsupport ⇑(window ρ e)) :
    ‖x - offset e‖ ≤ ρ / 2 :=
  (UniqueCFT.norm_le_euclidean_radius _).trans (Bump.centered_tsupport hρ _ hx)

theorem window_norm (hρ : 0 < ρ) (hr : ρ < 1 / 2) (he : radius e = 1)
    (hx : x ∈ tsupport ⇑(window ρ e)) : ‖x‖ ≤ 1 := by
  have hb := (UniqueCFT.norm_le_euclidean_radius e).trans_eq he
  have ha : ‖offset e‖ ≤ 1 / 2 := by
    rw [offset, norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith
  exact (norm_le_norm_sub_add x (offset e)).trans
    (by linarith only [ha, window_distance hρ hx, hr])

/-- Every cross-window displacement is close to the selected direction. -/
theorem window_direction (hρ : 0 < ρ) (hx : x ∈ tsupport ⇑(window ρ e))
    (hy : y ∈ tsupport ⇑(window ρ (-e))) : dist (x - y) e ≤ ρ := by
  rw [dist_eq_norm, ← offset_sub e, sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add (window_distance hρ hx)
    (window_distance hρ hy)).trans_eq (add_halves ρ))

theorem windows_disjoint (hρ : 0 < ρ) (hr : ρ < 1 / 2) (he : radius e = 1) :
    Disjoint (tsupport ⇑(window ρ e)) (tsupport ⇑(window ρ (-e))) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have hd := window_direction hρ hx hy
  rw [sub_self, dist_zero_left] at hd
  linarith only [hd, he, hr, Shear.radius_bound e]

/-- Pull a point of the closed support back to the unscaled window. -/
theorem transport_support {f : RealTest} {p : Point 2} (hs : 0 < s)
    (hx : x ∈ tsupport ⇑(transport p hs f)) : s⁻¹ • (x - p) ∈ tsupport ⇑f := by
  have hc : Continuous (fun z : Point 2 => s⁻¹ • (z - p)) :=
    (continuous_id.sub continuous_const).const_smul s⁻¹
  refine closure_minimal ?_ ((isClosed_tsupport ⇑f).preimage hc) hx
  intro z hz
  apply subset_tsupport
  rw [Function.mem_support, transport_apply] at hz
  exact right_ne_zero_of_mul hz

theorem transport_disjoint {f g : RealTest} (p : Point 2) (hs : 0 < s)
    (hfg : Disjoint (tsupport ⇑f) (tsupport ⇑g)) :
    Disjoint (tsupport ⇑(transport p hs f)) (tsupport ⇑(transport p hs g)) :=
  Set.disjoint_left.mpr fun _ hx hy =>
    Set.disjoint_left.mp hfg (transport_support hs hx) (transport_support hs hy)

end StressTensor.IsingIII.Strain
end
