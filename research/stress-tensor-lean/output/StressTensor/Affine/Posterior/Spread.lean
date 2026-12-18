module

public import UniqueCFT.Lattice.Collision.Scale
public import UniqueCFT.Lattice.Overlap.Dose
public import UniqueCFT.Observation.Collision.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A cell mass can be much smaller than a single lattice cell. Below
mesh size the mass contributes three powers of the width, cancelling
the singular part of the auxiliary dose. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Posterior

open ConstructiveQFT.Model.Ising3D.ScalingLimit UniqueCFT.Overlap
open UniqueCFT.Lattice.Collision (unit)
open UniqueCFT.Observation.Collision (dose)

private theorem volume_le {Q W C w : ℝ} (hW : 0 ≤ W) (hw : 0 ≤ w)
    (hC : Q ^ 2 * W ^ 3 ≤ C) :
    (Q * (W * w) ^ (3/2 : ℝ)) ^ 2 ≤ C * w ^ 3 := by
  rw [mul_pow, ← Real.rpow_mul_natCast (mul_nonneg hW hw),
    show (3 / 2 : ℝ) * (↑(2 : ℕ) : ℝ) = (↑(3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hC (pow_nonneg hw _)

private theorem growth {γ c C w u : ℝ} (hg : 0 < γ) (hc : 0 < c) (hC : 0 < C)
    (hw : 0 < w) (hu : w ≤ u) :
    dose γ c w * (C * w ^ 3) ≤ dose γ c u * (C * u ^ 3) := by
  have he (v : ℝ) (hv : 0 < v) :
      dose γ c v * (C * v ^ 3) = c * C * v ^ (2 * γ) := by
    unfold dose
    rw [Real.rpow_sub hv, Real.rpow_ofNat]
    field_simp
  rw [he _ hw, he _ (hw.trans_le hu)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hw.le hu (by positivity)) (by positivity)

private theorem mesh_unit (ν : CriticalState) (s : ℝ) :
    (1 / s) ^ 3 * (unit ν s) ^ 2 = (varianceScale ν s)⁻¹ := by
  rw [unit, inv_pow, Real.sq_sqrt (axial_pos ν s).le, one_div, inv_pow,
    varianceScale, mul_inv]

theorem spread_dose (ν : CriticalState) {γ Q W dmax c₀ : ℝ}
    (hg : 0 < γ) (hd : DoseBound ν γ) (_hQ : 1 ≤ Q) (hW : 1 ≤ W)
    (hmax : 0 < dmax) (hc : 0 < c₀) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ (s w m : ℝ), 1 ≤ s → 1 ≤ δ * s → 0 < w → w ≤ δ → 0 ≤ m →
        m * (unit ν s)^2 ≤ dmax / varianceScale ν s →
        m ≤ (Q * (W * w) ^ (3 / 2 : ℝ)) ^ 2 →
        dose γ c w * m * (unit ν s)^2 ≤ c₀ / varianceScale ν (max 1 (w * s)) := by
  let C := max dmax (Q ^ 2 * W ^ 3)
  have hC := hmax.trans_le (le_max_left dmax (Q ^ 2 * W ^ 3))
  obtain ⟨c, δ, hc', hδ, hδ', h⟩ := hd C c₀ hC hc
  refine ⟨c, δ, hc', hδ, hδ', ?_⟩
  intro s w m hs hs' hw hw' _ hm hm'
  have hs₀ := zero_lt_one.trans_le hs
  have hv := varianceScale_pos ν hs₀
  have hstep (u : ℝ) (hu : 0 < u) (hu' : u ≤ δ) (hu'' : 1 ≤ u*s) :
      dose γ c u * (C / varianceScale ν s) ≤ c₀ / varianceScale ν (u * s) := by
    simpa only [add_zero] using h u s hu hu' hu'' (dose γ c u * (C / varianceScale ν s)) 0
      (by unfold dose; exact le_of_eq (by ring)) (div_nonneg hC.le hv.le)
  rcases le_total 1 (w * s) with hws | hws
  · rw [max_eq_right hws, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hm.trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hv.le))
      (show 0 ≤ dose γ c w by unfold dose; positivity)).trans (hstep w hw hw' hws)
  · have he : 1 / s * s = 1 := div_mul_cancel₀ _ hs₀.ne'
    have ht := hstep (1 / s) (by positivity) ((div_le_iff₀ hs₀).mpr hs') he.ge
    rw [he] at ht
    rw [max_eq_left hws]
    have hb : m ≤ C * w ^ 3 := hm'.trans
      (volume_le (zero_le_one.trans hW) hw.le (le_max_right _ _))
    have hmono := growth hg hc' hC hw ((le_div_iff₀ hs₀).mpr hws)
    refine le_trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hb (show 0 ≤ dose γ c w by unfold dose; positivity)).trans
        hmono) (sq_nonneg _)) ?_
    rw [mul_assoc, mul_assoc, mesh_unit, ← div_eq_mul_inv]
    exact ht

end StressTensor.Affine.Posterior
end
