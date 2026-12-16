module

public import UniqueCFT.Lattice.FiniteArm.Mask
public import UniqueCFT.Selection.Inner.Retained

/-!
# Lattice masks with a reserved transport term

The retained slope increases as the aperture closes. It pays for at
least half the unit-aperture power slope at every physical time.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real Loop
open UniqueCFT.Entropy.Sweep Inner
open QFTModel.Ising3D

def reserve (p C ε : ℝ) := C * (p + ε ^ (1/12 : ℝ))

def baseMask (p : ℝ) := angleMask (powerCut p 1)

def retainedMask (p C ε : ℝ) := angleMask (retainedCut p ε (reserve p C ε))

/-- The reserve is checked once at the largest aperture. -/
structure Reserve (p C η : ℝ) : Prop where
  power : 0 < p
  constant : 0 ≤ C
  width : 0 < η
  small : η < 1
  half : reserve p C η ≤ 1/2

variable {p C η ε ε' α : ℝ}

theorem reserve_mono (p : ℝ) (hc : 0 ≤ C) (hε : 0 < ε) (he : ε ≤ ε') :
    reserve p C ε ≤ reserve p C ε' :=
  mul_le_mul_of_nonneg_left (add_le_add_right
    (Real.rpow_le_rpow hε.le he (by norm_num : (0:ℝ) ≤ 1/12)) p) hc

theorem Reserve.bounds (h : Reserve p C η) (he : ε ∈ Ioc 0 η) :
    reserve p C ε ∈ Icc 0 (1/2) := by
  have := h.power
  have := h.constant
  have := he.1
  exact ⟨by unfold reserve; positivity,(reserve_mono p h.constant he.1 he.2).trans h.half⟩

theorem Reserve.base (h : Reserve p C η) : Horizontal (baseMask p) 1 :=
  ⟨powerCut_valid h.power.le zero_lt_one,fun r _ => angleMask_add _ r⟩

theorem Reserve.retained (h : Reserve p C η) (he : ε ∈ Ioc 0 η) :
    Horizontal (retainedMask p C ε) ε :=
  ⟨retainedCut_valid h.power.le he.1 (h.bounds he).1
    ((h.bounds he).2.trans (by norm_num)),fun r _ => angleMask_add _ r⟩

theorem Reserve.half_base (h : Reserve p C η) (he : ε ∈ Ioc 0 η) (r : ℝ) (z : ℂ) :
    (1/2 : ℝ) * baseMask p r z ≤ retainedMask p C ε r z := by
  let θ := tipAngle r z
  have hθ : 0 ≤ θ := arccos_nonneg _
  have hw := h.bounds he
  have h₁ := (retainedCut_sandwich h.power.le zero_lt_one hθ hw.1).1
  have h₂ := retainedCut_mono h.power he.1 (he.2.trans h.small.le) hθ hw.1 le_rfl
    (hw.2.trans (by norm_num))
  refine (mul_le_mul_of_nonneg_right ?_ (powerCut_nonneg p zero_lt_one hθ)).trans
    (h₁.trans h₂)
  linarith only [hw.2]

theorem Reserve.antitone (h : Reserve p C η) (r : ℝ) (z : ℂ) :
    AntitoneOn (fun ε => retainedMask p C ε r z) (Ioc 0 η) := by
  intro u hu v hv huv
  exact retainedCut_mono h.power hu.1 huv (arccos_nonneg _)
    (h.bounds hu).1 (reserve_mono p h.constant hu.1 huv)
    ((h.bounds hv).2.trans (by norm_num))

/-- Fixed unit-aperture power reading of the original lattice. -/
def baseReading (ν : CriticalState) (α p : ℝ) := cutReading ν α (baseMask p)

/-- Retained angular reading, after convolution. -/
def retainedReading (ν : CriticalState) (α p C ε : ℝ) :=
  cutReading ν α (retainedMask p C ε)

variable (ν : CriticalState)

theorem Reserve.base_le (h : Reserve p C η) (hα : 0 < α) (he : ε ∈ Ioc 0 η) (t : ℝ) :
    baseReading ν α p t ≤ 2 * retainedReading ν α p C ε t := by
  have hl := cutReading_mono ν hα h.base (h.retained he)
    (fun r _ z => h.half_base he r z) t
  unfold baseReading retainedReading
  linarith only [hl]

theorem Reserve.reading_antitone (h : Reserve p C η) (hα : 0 < α) (t : ℝ) :
    AntitoneOn (fun ε => retainedReading ν α p C ε t) (Ioc 0 η) := by
  intro u hu v hv huv
  have hl := cutReading_mono ν hα (h.retained hv) (h.retained hu) (c := 1)
    (fun r _ z => (one_mul _).le.trans (h.antitone r z hu hv huv)) t
  exact (one_mul _).ge.trans hl

end UniqueCFT.Selection.FiniteArm
end
