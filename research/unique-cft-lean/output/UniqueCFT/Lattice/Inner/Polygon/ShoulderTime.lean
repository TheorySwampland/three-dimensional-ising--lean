module

public import UniqueCFT.Lattice.Inner.Polygon.ArcPrice
public import UniqueCFT.Lattice.Inner.Polygon.CapMean
public import UniqueCFT.Lattice.Inner.Polygon.RectangleEnvelope
public import UniqueCFT.Lattice.Loop.ForceSoloBand
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The isolated-shoulder estimate already required for angular
transport pays the weighted radial error at every polygon order.
It suffices that it holds up to one fixed positive aperture. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open UniqueCFT.Geometry.Polygon
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Loop QFTModel.Ising3D
open UniqueCFT.Entropy.Sweep.Inner.Polygon Shoulder WingMotion

namespace PolygonLabel

variable {ν : CriticalState} {n : ℕ} {α p a b q s θ φ : ℝ}


variable {c D K A X : ℝ}

def radialScale (ν : CriticalState) (α p : ℝ) (n : ℕ) (t : ℝ) :=
  1 + armReading ν α 1 t + (n:ℝ)^p * baseReading ν α p t

theorem radialScale_unit (ν : CriticalState) (hα : 0 < α) (p : ℝ) (n : ℕ) (t : ℝ) :
    1 + armReading ν α 1 t ≤ radialScale ν α p n t :=
  le_add_of_nonneg_right (mul_nonneg (rpow_nonneg (Nat.cast_nonneg n) _)
    (baseReading_nonneg ν hα p t))

theorem radialScale_one (ν : CriticalState) (hα : 0 < α) (p : ℝ) (n : ℕ) (t : ℝ) :
    1 ≤ radialScale ν α p n t :=
  (le_add_of_nonneg_right (unit_reading_nonneg ν hα t)).trans (radialScale_unit ν hα p n t)

theorem radialScale_power (ν : CriticalState) (hα : 0 < α) (p : ℝ) (n : ℕ) (t : ℝ) :
    (n:ℝ)^p * baseReading ν α p t ≤ radialScale ν α p n t :=
  le_add_of_nonneg_left (add_nonneg zero_le_one (unit_reading_nonneg ν hα t))

theorem radialScale_base (ν : CriticalState) (hα : 0 < α) (hp : 0 < p)
    (hn : 2 ≤ n) (t : ℝ) : baseReading ν α p t ≤ radialScale ν α p n t :=
  (le_mul_of_one_le_left (baseReading_nonneg ν hα p t)
    (one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n) : 1 ≤ (n:ℝ)) hp.le)).trans
    (radialScale_power ν hα p n t)

theorem shoulderSize_power (hn : 2 ≤ n) (hb : b ∈ Ioc (0:ℝ) 1) (hp : 0 < p) :
    (2*shoulderSize n b)^(-p) ≤ b^(-p) * (n:ℝ)^p := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn₀ := zero_lt_one.trans_le hn'
  have hs : b/n ≤ shoulderSize n b := by
    unfold shoulderSize
    split
    · exact div_le_div_of_nonneg_right (by linarith only [hb.2,pi_gt_three] : b ≤ π) hn₀.le
    exact div_le_self hb.1.le hn'
  have hx := hs.trans (le_mul_of_one_le_left (shoulderSize_pos hn hb.1).le one_le_two)
  have he := rpow_le_rpow_of_nonpos (div_pos hb.1 hn₀) hx (neg_nonpos.mpr hp.le)
  rw [div_rpow hb.1.le hn₀.le, rpow_neg hn₀.le,div_inv_eq_mul] at he
  exact he

def soloFactor (b p c K A : ℝ) := 64*A + (K+1) * ((2/c^2 + 1) * b^(-p))

theorem soloFactor_nonneg (hb : 0 < b) (hK : 0 ≤ K) (hA : 0 ≤ A) (p c : ℝ) :
    0 ≤ soloFactor b p c K A := by
  unfold soloFactor
  positivity

theorem shoulderTime (h : FarArmBound ν α (4*b) c D K A)
    (hα : 0 < α) (hb : b ∈ Ioc (0:ℝ) (1/4)) (hp : p ∈ Ioc (0:ℝ) (1/12))
    (hc : 0 < c) (hc' : c ≤ 1) (hD : 0 ≤ D) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hn : 2 ≤ n) (t : ℝ) :
    Weighted α (solo ν (shoulderSize n b)) t ∧
    smooth α (solo ν (shoulderSize n b)) t ≤ soloFactor b p c K A * radialScale ν α p n t := by
  have he : 2 * shoulderSize n b ∈ Ioc 0 (4*b) :=
    ⟨mul_pos two_pos (shoulderSize_pos hn hb.1),by linarith only [(shoulderSize_le n hb.1).1]⟩
  have hε : 2 * shoulderSize n b ∈ Ioc (0:ℝ) 1 :=
    ⟨he.1,by linarith only [he.2,hb.2]⟩
  obtain ⟨hi,hu⟩ := h.solo hα (by linarith only [hb.2,pi_gt_three]) hc hD hK hA he t
  refine ⟨hi,hu.trans ?_⟩
  have h₁ := tipMean_band ν hα hp.1 hp.2 hc hc' hε ⟨half_le_self hε.1.le,le_rfl⟩ t
  have h₂ := capMean_base ν hα hp.1 hε t
  have h₃ := shoulderSize_power hn ⟨hb.1,by linarith only [hb.2]⟩ hp.1
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_right h₃ (baseReading_nonneg ν hα p t))
  rw [mul_assoc] at h₄
  have h₅ := h₄.trans (mul_le_mul_of_nonneg_left (radialScale_power ν hα p n t)
    (rpow_nonneg hb.1.le _))
  rw [soloFactor,add_mul (64*A)]
  apply add_le_add
  · exact mul_le_mul (mul_le_of_le_one_right (by positivity)
      (rpow_le_one hε.1.le hε.2 (by norm_num))) (radialScale_unit ν hα p n t)
      (add_nonneg zero_le_one (unit_reading_nonneg ν hα t)) (by positivity)
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left h₅ (by positivity)))
    (by positivity)

end PolygonLabel
end UniqueCFT.Selection.FiniteArm
end
