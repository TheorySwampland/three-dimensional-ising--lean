module

public import UniqueCFT.Lattice.Inner.Polygon.ShoulderTime
public import UniqueCFT.Lattice.Inner.Polygon.RadialBound
public import UniqueCFT.Lattice.Inner.Radial.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Both physical polygon conclusions use the same single far-arm
comparison as the angular work estimate and the averaged common arc.
The signed first variation and the estimates at the square are supplied
by the critical lattice. -/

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

def radialConstant (b p c K A X : ℝ) :=
  arcFactor b * (soloFactor b p c K A + (b/4)⁻¹) + 8*X

theorem radialConstant_nonneg (hb : 0 < b) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hX : 0 ≤ X) (p c : ℝ) : 0 ≤ radialConstant b p c K A X :=
  add_nonneg (mul_nonneg (arcFactor_nonneg hb)
    (add_nonneg (soloFactor_nonneg hb hK hA p c) (by positivity))) (by positivity)

theorem arcPrice_time (h : FarArmBound ν α (4*b) c D K A)
    (hα : 0 < α) (hb : b ∈ Ioc (0:ℝ) (1/4)) (hp : p ∈ Ioc (0:ℝ) (1/12))
    (hc : 0 < c) (hc' : c ≤ 1) (hD : 0 ≤ D) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hX : 0 ≤ X) (hn : 2 ≤ n) (t : ℝ) :
    Weighted α (arcPrice ν p b (shoulderSize n b) X) t ∧
    smooth α (arcPrice ν p b (shoulderSize n b) X) t ≤
      radialConstant b p c K A X * radialScale ν α p n t := by
  obtain ⟨hi,hu⟩ := shoulderTime h hα hb hp hc hc' hD hK hA hn t
  have hj : Weighted α (cutSlope ν (baseMask p)) t :=
    (horizontal_angle (powerTest p)).slope_weighted ν hα t
  have he := hj.scale ((b/4)⁻¹)
  have hf := (hi.add he).scale (arcFactor b)
  have hg := weighted_const hα (8*X) t
  refine ⟨hf.add hg,?_⟩
  unfold arcPrice
  rw [smooth_add hf hg,smooth_scale,smooth_add hi he,smooth_scale,smooth_constant hα]
  have hh := mul_le_mul_of_nonneg_left (radialScale_base ν hα hp.1 hn t)
    (inv_nonneg.mpr (div_nonneg hb.1.le (by norm_num : (0:ℝ) ≤ 4)))
  have hx := le_mul_of_one_le_right (by positivity : 0 ≤ 8*X) (radialScale_one ν hα p n t)
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hu hh)
    (arcFactor_nonneg hb.1)) hx).trans_eq ?_
  unfold radialConstant
  ring

end PolygonLabel
end UniqueCFT.Selection.FiniteArm

namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Real Filter QFTModel.Ising3D
open UniqueCFT.Entropy.Sweep FiniteArm FiniteArm.PolygonLabel

variable {ν : CriticalState} {α p γ b c D K A X E H ρ C η : ℝ} {n₀ : ℕ}

theorem FarArmBound.radial_upper (h : FarArmBound ν α E c D K A)
    (hα : 0 < α) (hE : 0 < E) (hp : p ∈ Ioc (0:ℝ) (1/12))
    (hc : 0 < c) (hc' : c ≤ 1) (hD : 0 ≤ D) (hK : 0 ≤ K) (hA : 0 ≤ A) :
    ∃ U : ℝ, 0 ≤ U ∧ RadialUpper ν α p U := by
  obtain ⟨X,hX,hx⟩ := planePairLog_bounds ν
  let d := min E 1 / 4
  have hd : d ∈ Ioc (0:ℝ) (1/4) :=
    ⟨div_pos (lt_min hE zero_lt_one) (by norm_num),
      div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)⟩
  have he : 4*d ≤ E := by unfold d; linarith only [min_le_left E 1]
  have hf : FarArmBound ν α (4*d) c D K A :=
    fun β hβ => h β ⟨hβ.1,hβ.2.trans he⟩
  refine ⟨_,radialConstant_nonneg hd.1 hK hA hX.le p c,fun n hn =>
    ⟨_,arcPrice_measurable ν p d (shoulderSize n d) X,
      arcPrice_nonneg ν p hd.1 (shoulderSize_mem hn hd.1) hX.le,
      arcPrice_time hf hα hd hp hc hc' hD hK hA hX.le hn,?_⟩⟩
  intro q hq
  filter_upwards [ae_restrict_mem measurableSet_Iio,radialFormula ν n hn q hq] with s hs hh
  rw [hh]
  exact arc_derivative_upper ν hn ((lt_log_iff_exp_lt hq).mp hs)
    ⟨hp.1,by linarith only [hp.2]⟩ ⟨hd.1,by linarith only [hd.2]⟩ (hx s)

theorem FarArmBound.polygon_bounds (h : FarArmBound ν α E c D K A)
    (hE : 0 < E) (hc : 0 < c) (hc' : c ≤ 1) (hD : 0 ≤ D) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hs : SeamBudget ν uniform α b H ρ n₀)
    (hr : PolygonRange α p γ b H ρ)
    (hα : α ≤ 1/8) (hγ : γ ≤ 1/4) (hρ : ρ ≤ π/2) (hw : Reserve p C η) :
    ∃ B δ L : ℝ, 0 < B ∧ 0 < δ ∧ 0 < L ∧ PolygonMean ν α p γ B ∧
      PolygonLoss ν α p C η δ L := by
  have hp : p ≤ 1/12 := by linarith only [hr.small,mul_nonneg hr.growth hr.power,hγ]
  obtain ⟨_,hu,hh⟩ := h.radial_upper hr.time hE ⟨hw.power,hp⟩ hc hc' hD hK hA
  exact (radialFormula ν).bounds hh hs hr hu hα hγ hρ hw

end UniqueCFT.Selection.Loop
end
