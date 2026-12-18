module

public import StressTensor.Ward.Quadratic.Crop
public import StressTensor.Contact.CoarseScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Localizing either Taylor channel incurs fourth order error in the
physical cell width. The microscopic mesh tends to zero first and the
estimate includes the last occupied layer of cells. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward.Quadratic

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)

open Filter
open StressTensor.Affine.Locality (RawLocal)
open StressTensor.Contact (physicalBox coarseSide coarseSide_bounds coarseSide_pos
  coarseCutoff coarse_cutoff_large coarse_radius_small coarse_size_large coarse_width_tendsto)
open scoped Topology

variable {ω h a R B C : ℝ} {ν : CriticalState} {V : ℝ → Site → Variation} {n : ℕ}

theorem absorb (hω : 0 < ω) (hB : 0 < B) (hh : 0 < h) (hb : h ≤ 1/B) :
    B * (coarseCutoff ω h)^(-(5 / ω)) ≤ h^4 := by
  rw [coarseCutoff, ← Real.rpow_mul hh.le,
    show -ω * -(5 / ω) = (5 : ℝ) by field_simp, Real.rpow_ofNat]
  have hb' := (le_div_iff₀' hB).mp hb
  rw [show B * h ^ 5 = (B*h)*h^4 by ring]
  exact mul_le_of_le_one_left (by positivity) hb'

theorem small_radius (ha : 0 < a) (hM : 1 ≤ coarseCutoff ω h)
    (hr : 4 * coarseCutoff ω h * h < R/2) (hs : 2 ≤ h * a⁻¹) :
    (coarseSide h a⁻¹ : ℝ) * coarseCutoff ω h < R/a/4 := by
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (coarseSide_bounds hs).2
    (zero_le_one.trans hM)) ?_
  have he := mul_lt_mul_of_pos_right hr (inv_pos.mpr ha)
  rw [div_eq_mul_inv R a]
  linarith

theorem tail (hraw : RawLocal ν 1 1) (hR : 0 < R) (hω : 0 < ω) (hω' : ω < 1)
    (hC : 0 ≤ C) (hremote : Remote R V)
    (ho : ∀ a, 0 < a → ∀ y, OrderBound n C a y (V a y))
    (hv : ∀ a, 0 < a → ∀ y, SlopeBound n C a y (V a y)) :
    Remainder.Tail ν R ω V := by
  obtain ⟨B, hB, h⟩ := hraw (1 + C * (4 * R)^n) (5/ω) (by positivity) (by positivity)
  filter_upwards [self_mem_nhdsWithin, (coarse_cutoff_large hω).eventually (eventually_ge_atTop 1),
    (coarse_radius_small hω').eventually_lt_const (half_pos hR),
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (by positivity : (0 : ℝ) < 1/B))]
    with t ht hM hr hb
  change 0 < t at ht
  filter_upwards [self_mem_nhdsWithin, ((coarse_width_tendsto ht).comp
    tendsto_inv_nhdsGT_zero).eventually h, tendsto_inv_nhdsGT_zero.eventually (coarse_size_large ht),
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hR)]
    with a ha hlocal hs hle
  change 0 < a at ha
  have hL : 1 ≤ R/a := (one_le_div ha).mpr hle
  intro D s M y hy
  exact (crop_bound hR ha hL hC (coarseSide_pos t a⁻¹) hM (small_radius ha hM hr hs)
    (by positivity : 0 ≤ 5/ω) hB hlocal.1 hlocal.2 hremote hy
    (ho a ha y) (hv a ha y)).mono (absorb hω hB ht hb)

theorem quadratic_tail (hraw : RawLocal ν 1 1) (hR : 0 < R)
    (hω : 0 < ω) (hω' : ω < 1) {v : Fin 3 → RealTest} (hv : Supported R v) (Δ : ℝ) :
    Remainder.Tail ν R ω (fun a => quadratic a Δ v) :=
  tail hraw hR hω hω' (size_nonneg v Δ 1) (hv.quadratic_remote Δ)
    (fun _ ha y => quadratic_bound ha Δ v y) (fun _ ha y => quadratic_slope ha Δ v y)

theorem remainder_tail (hraw : RawLocal ν 1 1) (hR : 0 < R)
    (hω : 0 < ω) (hω' : ω < 1) {v : Fin 3 → RealTest} (hv : Supported R v) (Δ : ℝ) :
    Remainder.Tail ν R ω (fun a => remainder a Δ v) :=
  tail hraw hR hω hω' (size_nonneg v Δ 2) (hv.remainder_remote Δ)
    (fun _ ha y => remainder_bound ha Δ v y) (fun _ ha y => remainder_slope ha Δ v y)

end StressTensor.Ward.Quadratic
end
