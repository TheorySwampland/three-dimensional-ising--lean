module

public import UniqueCFT.Conformal.Radial.Transmission
import Mathlib.Tactic.Linarith

/-! Insertion of a radial eigenmode into the open unit ball. A
representative on any smaller sphere gives the same conditional vector,
and nested insertions compose exactly. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (exp exp_pos)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d r s : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ)
    {c z : Point 2} {w : Space μ}

def fieldAt (d : ℝ) (w : Space μ) (c : Point 2) : Space μ :=
  ((1-radius c)^d)⁻¹ • transmit hμ hs c (1-radius c) w

theorem fieldAt_zero (d : ℝ) (w : Space μ) : fieldAt hμ hs d w 0 = w := by
  simp [fieldAt,radius_is_norm,transmit_unit]

theorem fieldAt_eq (hw : Mode hcf.1 d w) (hr : 0 < r) (hc : r + radius c ≤ 1) :
    fieldAt hμ hcf.1 d w c = (r^d)⁻¹ • transmit hμ hcf.1 c r w := by
  let R := 1-radius c
  have hb : r ≤ R := le_sub_iff_add_le.mpr hc
  have hp : 0 < R := hr.trans_le hb
  have he := transmit_shrink hμ hcf hp (c := c) (by unfold R; linarith)
    (div_pos hr hp) ((div_le_one hp).mpr hb) hw
  rw [mul_div_cancel₀ r hp.ne',Real.div_rpow hr.le hp.le] at he
  rw [he,smul_smul,div_eq_mul_inv,inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hr d).ne']
  rfl

theorem transmit_field (hw : Mode hcf.1 d w) (hr : 0 < r) (hc : r + radius c ≤ 1)
    (hz : radius z < 1) :
    transmit hμ hcf.1 c r (fieldAt hμ hcf.1 d w z) =
      r^d • fieldAt hμ hcf.1 d w (c+r • z) := by
  let s := 1-radius z
  have hs : 0 < s := sub_pos.mpr hz
  have hb : s + radius z ≤ 1 := by unfold s; linarith
  have hi : r*s + radius (c+r • z) ≤ 1 := by
    have ht := radius_add c (r • z)
    rw [radius_scale hr] at ht
    have h := mul_le_mul_of_nonneg_left hb hr.le
    rw [mul_add,mul_one] at h
    linarith
  rw [fieldAt_eq hμ hcf hw hs hb,map_smul,transmit_comp hμ hcf hr hc hs hb,
    fieldAt_eq hμ hcf hw (mul_pos hr hs) hi,Real.mul_rpow hr.le hs.le,
    smul_smul,mul_inv,mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hr d).ne']

theorem fieldAt_scale (hw : Mode hcf.1 d w) (hz : radius z < 1)
    {t : ℝ} (ht : 0 ≤ t) :
    S hcf.1 t (fieldAt hμ hcf.1 d w z) =
      exp (-t*d) • fieldAt hμ hcf.1 d w (exp (-t) • z) := by
  have he := transmit_field hμ hcf hw (exp_pos (-t)) (c := 0)
    (by simpa [radius_is_norm] using Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)) hz
  rw [transmit_concentric,Real.log_exp,neg_neg,zero_add,Real.rpow_def_of_pos (exp_pos _),
    Real.log_exp] at he
  exact he

end UniqueCFT.Radial
end
