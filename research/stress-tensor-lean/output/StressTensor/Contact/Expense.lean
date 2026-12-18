module

public import StressTensor.Contact.NoiseRadius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two direct estimates for the full lattice-center count. Two
nearby magnetic labels supply the power 9/2. Arbitrarily small
localization tails are paid using the coarse cell width alone. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open Filter
open StressTensor.Agreement (physical_box_volume)
open scoped Topology

variable {ω R C N ε h a : ℝ} {s t : ℕ}

theorem double_cost (ha : 0 < a) (ha' : a ≤ 1) (hR : 1 ≤ R) (hC : 0 < C)
    (hh : 2 ≤ h*a⁻¹) (hM : 1 ≤ coarseCutoff ω h) :
    let s := coarseSide h a⁻¹
    let t := enclosure s (coarseCutoff ω h)
    (s:ℝ)^(-3:ℝ) * ((physicalBox R a).card:ℝ) * (C * ((a*t)^(9/4:ℝ))^2) ≤
      (C * (2*R+1)^3) * noisePrice ω (3/2) h := by
  intro s t
  have ht : 0 < (t:ℝ) := by unfold t; exact_mod_cast enclosure_pos s (coarseCutoff ω h)
  have hR' := zero_lt_one.trans_le hR
  have hpow : ((a*t)^(9/4:ℝ))^2 = (a*t)^3 * (a*t)^(3/2:ℝ) := by
    rw [sq,← Real.rpow_add (by positivity : 0 < a*t),
      show (9/4:ℝ) + 9/4 = 3+3/2 by norm_num,Real.rpow_add (by positivity : 0 < a*t),
      Real.rpow_ofNat]
  calc
    _ = (C * (((physicalBox R a).card:ℝ) * a^3)) *
        ((s:ℝ)^(-3:ℝ) * ((t:ℝ)^3 * (a*t)^(3/2:ℝ))) := by rw [hpow]; ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (physical_box_volume ha ha' hR'.le) hC.le)
      (enclosure_price ha hh hM (by norm_num)) (by positivity) (by positivity)

theorem double_expense (hw : 0 < ω) (hw' : ω < 1/3) (hC : 0 < C) (hR : 1 ≤ R)
    (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ a in 𝓝[>] (0:ℝ),
      let s := coarseSide h a⁻¹
      let M := coarseCutoff ω h
      let t := ⌊(s:ℝ)*M⌋₊ + 1
      (s:ℝ)^(-3:ℝ) * ((physicalBox R a).card:ℝ) * (C * ((a*t)^(9/4:ℝ))^2) ≤ ε := by
  have hg : 3*ω < (3/2)*(1-ω) := by linarith only [hw']
  have ht := (noise_price_limit hg).const_mul (C * (2*R+1)^3)
  rw [mul_zero] at ht
  filter_upwards [self_mem_nhdsWithin,ht.eventually_le_const hε,
    (coarse_cutoff_large hw).eventually (eventually_ge_atTop 1)] with h hh he hM
  filter_upwards [self_mem_nhdsWithin,mesh_zero.eventually_le_const zero_lt_one,
    tendsto_inv_nhdsGT_zero.eventually (coarse_size_large hh)] with a ha ha' hs
  exact (double_cost ha ha' hR hC hs hM).trans he

theorem tail_cost (ha : 0 < a) (ha' : a ≤ 1) (hR : 1 ≤ R) (hC : 0 < C)
    (hh : 0 < h) (hs : 2 ≤ h*a⁻¹) (ω N : ℝ) :
    (coarseSide h a⁻¹:ℝ)^(-3:ℝ) * ((physicalBox R a).card:ℝ) *
      (C * (coarseCutoff ω h)^(-N)) ≤ ((2*R+1)^3 * C * 8) * h^(ω*N-3) := by
  let s := (coarseSide h a⁻¹:ℝ)
  have hsp : 0 < s := by unfold s; exact_mod_cast coarseSide_pos h a⁻¹
  have hsa : h/2 ≤ s*a := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (coarseSide_bounds hs).1 ha.le)
    exact le_of_eq (by field_simp)
  have hv := physical_box_volume ha ha' (zero_le_one.trans hR)
  have hM : 0 < coarseCutoff ω h := Real.rpow_pos_of_pos hh _
  have hq : (coarseCutoff ω h)^(-N) = h^(ω*N) := by
    rw [coarseCutoff,← Real.rpow_mul hh.le,neg_mul_neg]
  change s^(-3:ℝ) * _ * _ ≤ _
  calc
    _ = (((physicalBox R a).card:ℝ) * a^3) * C * ((coarseCutoff ω h)^(-N)) *
        (s*a)^(-3:ℝ) := by
      rw [Real.rpow_neg hsp.le,Real.rpow_neg (by positivity : 0 ≤ s*a),Real.rpow_ofNat,
        Real.rpow_ofNat]
      field_simp
    _ ≤ (2*R+1)^3 * C * ((coarseCutoff ω h)^(-N)) * (h/2)^(-3:ℝ) := by
      have hr := zero_lt_one.trans_le hR
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv hC.le)
        (by positivity)) (Real.rpow_le_rpow_of_nonpos (by positivity) hsa (by norm_num))
        (by positivity) (by positivity)
    _ = _ := by
      rw [hq,Real.rpow_neg (by positivity : 0 ≤ h/2),Real.rpow_ofNat,
        Real.rpow_sub hh,Real.rpow_ofNat]
      field_simp
      ring

theorem tail_expense (_hw : 0 < ω) (hN : 3 < ω*N) (hC : 0 < C) (hR : 1 ≤ R)
    (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ a in 𝓝[>] (0:ℝ),
      let s := coarseSide h a⁻¹
      let M := coarseCutoff ω h
      (s:ℝ)^(-3:ℝ) * ((physicalBox R a).card:ℝ) * (C * M^(-N)) ≤ ε := by
  have ht := (Unit.Ratio.small_power (sub_pos.mpr hN)).const_mul ((2*R+1)^3 * C * 8)
  rw [mul_zero] at ht
  filter_upwards [self_mem_nhdsWithin,ht.eventually_le_const hε] with h hh he
  filter_upwards [self_mem_nhdsWithin,mesh_zero.eventually_le_const zero_lt_one,
    tendsto_inv_nhdsGT_zero.eventually (coarse_size_large hh)] with a ha ha' hs
  exact (tail_cost ha ha' hR hC hh hs ω N).trans he

end StressTensor.Contact
end
