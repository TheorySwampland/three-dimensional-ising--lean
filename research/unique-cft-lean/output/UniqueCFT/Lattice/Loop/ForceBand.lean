module

public import UniqueCFT.Lattice.Loop.ForceWing
public import UniqueCFT.Selection.PotentialDensity
import Mathlib.Tactic.Linarith

/-! The physical fixed-angle band. All sample fields are built from
the actual critical-plane sweep. Only the comparison between the two
explicit angular readings is left for the anchor estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open Entropy Entropy.Sweep UniqueCFT.Geometry Real Set MeasureTheory Filter QFTModel.Ising3D
open scoped Topology ENNReal

variable {P : AngularProfile} {χ : ℝ × ℝ → ℝ} {B C β a c E L : ℝ} {i : ℕ}

/-- A radius test restricted to the range of the original quarter loop. -/
structure SectorTest (P : AngularProfile) (χ : ℝ × ℝ → ℝ) (B : ℝ) : Prop where
  label : LabelTest χ P.a P.b B
  nonneg : ∀ᵐ z ∂labelSquare P.a P.b, 0 ≤ χ z
  support : ∀ᵐ z ∂labelLaw P.a P.b χ, Comparable z

theorem exists_sectorTest (P : AngularProfile) (ha : P.a < 0) (hb : 0 < P.b) :
    ∃ χ B, SectorTest P χ B := by
  let δ := min (log 2 / 2) (min (-P.a) P.b)
  have hd : 0 < δ :=
    lt_min (half_pos (log_pos (by norm_num))) (lt_min (neg_pos.mpr ha) hb)
  have he : δ ≤ log 2 / 2 ∧ δ ≤ -P.a ∧ δ ≤ P.b := by
    rw [← le_min_iff, ← le_min_iff]
  have hu : (0 : ℝ) ∈ Icc (P.a + δ) (P.b - δ) :=
    ⟨by linarith only [he.2.1],by linarith only [he.2.2]⟩
  obtain ⟨φ,K,hφ,_,hs⟩ := PhysicalDensity.exists_local hd hu hu
  refine ⟨_,K,hφ.label,hφ.label_nonneg,?_⟩
  apply (ae_withDensity_iff hφ.label.measurable.ennreal_ofReal).mpr
  refine Eventually.of_forall fun z hz => ?_
  have hp := (ENNReal.ofReal_pos.mp (pos_of_ne_zero hz)).ne'
  have h₁ := right_ne_zero_of_mul (left_ne_zero_of_mul hp)
  have h₂ := right_ne_zero_of_mul (right_ne_zero_of_mul hp)
  have hx := hs (subset_tsupport φ (Function.mem_support.mpr h₁))
  have hy := hs (subset_tsupport φ (Function.mem_support.mpr h₂))
  have ht : exp (log 2) = 2 := exp_log (by norm_num)
  unfold Comparable
  rw [← ht, ← exp_add, ← exp_add, exp_le_exp, exp_le_exp]
  exact ⟨by linarith only [hx.1,hy.2,he.1],by linarith only [hy.1,hx.2,he.1]⟩

theorem SectorTest.observed (_h : SectorTest P χ B) :
    Observed (labelLaw P.a P.b χ) (fun z => exp z.1) ∧
    Observed (labelLaw P.a P.b χ) (fun z => exp z.2) := by
  have hh : labelLaw P.a P.b χ ≪ labelSquare P.a P.b := withDensity_absolutelyContinuous _ _
  have hm : ∀ᵐ z ∂labelLaw P.a P.b χ, z.1 ∈ Ioo P.a P.b ∧ z.2 ∈ Ioo P.a P.b :=
    hh.ae_le (labelSquare.interior P.a P.b)
  refine ⟨⟨measurable_exp.comp measurable_fst, exp P.b, ?_⟩,
    ⟨measurable_exp.comp measurable_snd, exp P.b, ?_⟩⟩
  · exact hm.mono fun z hz => (abs_of_pos (exp_pos _)).trans_le (exp_le_exp.mpr hz.1.2.le)
  · exact hm.mono fun z hz => (abs_of_pos (exp_pos _)).trans_le (exp_le_exp.mpr hz.2.2.le)

variable (ν : CriticalState)

/-- The single calibration estimate at one physical angle. -/
def ContactBound (P : AngularProfile) (χ : ℝ × ℝ → ℝ) (β a c E L : ℝ) :=
  ∀ t : ℝ, 0 ≤ t →
    (∫ z, Shoulder.anchorCost (planeEntropy ν) (exp t) (exp z.1) (exp z.2) β
        ∂labelLaw P.a P.b χ) ≤
      E * (1 + ∫ r in a..c, excess (planeEntropy ν) (exp t * r) (L * exp t))

variable (g : Shoulder.Balance (planeEntropy ν) P.η)

theorem fixedWing_table (hc : SectorTest P χ B) (hf : ForceControl (planeForce ν) P.η C)
    (hb : β ∈ Ioc 0 P.η) (hp : β ≤ π / 2)
    (hu : ContactBound ν P χ β a c E L) :
    Table P χ (fixedWing ν g β) (planeEntropy ν) (planeForce ν) β a c E L := by
  have := hc.label.probability hc.nonneg
  refine ⟨fun t => hc.support.mono fun _ hz => fixedWing_placed ν g ⟨hb,hz⟩ t,
    fun t _ => ?_, fun t ht => ?_, fixedWing_raw ν g _ β⟩
  · exact Shoulder.average (planeStripEntropy ν) g hf (Observed.const _ (exp t))
      hc.observed.1 hc.observed.2 (fun _ => exp_pos _) (fun _ => exp_pos _)
      (fun _ => exp_pos _) hb hp
      (hc.support.mono fun _ hz => fixedWing_physical ν g ⟨hb,hz⟩ t)
  · exact (integral_congr_ae (hc.support.mono fun _ hz =>
      (fixedWing_physical ν g ⟨hb,hz⟩ t).anchor)).trans_le (hu t ht)

/-- Payment by the active shoulder in lattice units. -/
def active (ε : ℝ) (z : MotionPoint) :=
  Shoulder.payment (planeEntropy ν) (exp z.2.2 * exp z.2.1.2)
    (exp z.2.2 * exp z.2.1.1) (ε * z.1)

include g in
/-- Physical input for one band. The sampled work is required only on
the support where both radius comparisons hold. -/
theorem fixedWing_band_of_bound {Z : MotionPoint → ℝ}
    (hc : SectorTest P χ B) (hf : ForceControl (planeForce ν) P.η C)
    (hp : P.scale i ≤ π / 2) (hw : RadiusWindow P a c E L)
    (hn : ∀ᵐ z ∂motionLaw P.a P.b, 0 ≤ Z z)
    (hv : ∀ᵐ z ∂motionLaw P.a P.b, 1 / 4 ≤ z.1 → Comparable z.2.1 →
      active ν (P.scale i) z ≤ Z z)
    (hu : ∀ᵐ β ∂volume.restrict (Icc (P.scale i / 4) (P.scale i)),
      ContactBound ν P χ β a c E L) :
    Nonempty (AnchoredBand ν P (planeForce ν) χ Z i) := by
  refine ⟨⟨fixedWing ν g,a,c,E,L,hw,fixedWing_band ν g _,?_,?_⟩⟩
  · filter_upwards [hn,hv] with z hz hv' hb
    rw [bandSample, ite_eq_left hb, fixedWing_work]
    split
    · rename_i ha
      exact hv' hb ha.2
    · exact hz
  · filter_upwards [hu,ae_restrict_mem measurableSet_Icc] with β hβ hβ'
    have hb : β ∈ Ioc 0 P.η :=
      ⟨by linarith only [(P.admissible i).1,hβ'.1],hβ'.2.trans (P.admissible i).2⟩
    exact fixedWing_table ν g hc hf hb (hβ'.2.trans hp) hβ

end UniqueCFT.Selection.Loop
end
