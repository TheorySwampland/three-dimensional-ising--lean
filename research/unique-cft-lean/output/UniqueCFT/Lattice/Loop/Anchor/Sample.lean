module

public import UniqueCFT.Lattice.Loop.ForceTest
public import UniqueCFT.Selection.Loop.Anchor.Density
public import UniqueCFT.Entropy.Loop.Anchor.Span
import Mathlib.Tactic.Linarith

/-! A single smooth test supported near equal physical radii.
Its sum coordinate lies between one and four. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open Entropy Entropy.Sweep Real MeasureTheory Set Filter QFTModel.Ising3D
open scoped ENNReal

namespace Anchor

abbrev central (P : AngularProfile) (χ : ℝ × ℝ → ℝ) :=
  ∀ᵐ z ∂labelLaw P.a P.b χ, transfer z ∈ Sweep.Anchor.sector

private theorem exp_small {x : ℝ} (hx : x ∈ Ioo (-(log 2/2)) (log 2/2)) :
    exp x ∈ Icc (1/2:ℝ) 2 := by
  have h₀ := log_pos (by norm_num : (1:ℝ) < 2)
  have h₁ : exp (-log 2) ≤ exp x := exp_le_exp.mpr (by linarith only [hx.1,h₀])
  have h₂ : exp x ≤ exp (log 2) := exp_le_exp.mpr (by linarith only [hx.2,h₀])
  rw [exp_neg,exp_log (by norm_num),← one_div] at h₁
  rw [exp_log (by norm_num)] at h₂
  exact ⟨h₁,h₂⟩

theorem exists_central (P : AngularProfile) (ha : P.a < 0) (hb : 0 < P.b) :
    ∃ χ B, SectorTest P χ B ∧ central P χ := by
  let δ := min (log 2 / 2) (min (-P.a) P.b)
  have hd : 0 < δ :=
    lt_min (half_pos (log_pos (by norm_num))) (lt_min (neg_pos.mpr ha) hb)
  have he : δ ≤ log 2 / 2 ∧ δ ≤ -P.a ∧ δ ≤ P.b := by
    rw [← le_min_iff,← le_min_iff]
  have hu : (0 : ℝ) ∈ Icc (P.a+δ) (P.b-δ) :=
    ⟨by linarith only [he.2.1],by linarith only [he.2.2]⟩
  obtain ⟨φ,K,hφ,_,hs⟩ := PhysicalDensity.exists_local hd hu hu
  let χ := labelBump P.a P.b 0 0 φ
  have hχ : ∀ᵐ z ∂labelLaw P.a P.b χ, Comparable z ∧ transfer z ∈ Sweep.Anchor.sector := by
    apply (ae_withDensity_iff hφ.label.measurable.ennreal_ofReal).mpr
    refine Eventually.of_forall fun z hz => ?_
    have hp := (ENNReal.ofReal_pos.mp (pos_of_ne_zero hz)).ne'
    have h₁ := right_ne_zero_of_mul (left_ne_zero_of_mul hp)
    have h₂ := right_ne_zero_of_mul (right_ne_zero_of_mul hp)
    have hx := hs (subset_tsupport φ (Function.mem_support.mpr h₁))
    have hy := hs (subset_tsupport φ (Function.mem_support.mpr h₂))
    rw [sub_zero] at hx hy
    have hr : Comparable z := by
      have ht : exp (log 2) = 2 := exp_log (by norm_num)
      unfold Comparable
      rw [← ht, ← exp_add, ← exp_add, exp_le_exp, exp_le_exp]
      exact ⟨by linarith only [hx.1,hy.2,he.1],by linarith only [hy.1,hx.2,he.1]⟩
    have hw := Ioo_subset_Ioo (neg_le_neg he.1) he.1
    obtain ⟨hR,hR'⟩ := exp_small (hw hx)
    obtain ⟨hr₁,hr₂⟩ := exp_small (hw hy)
    refine ⟨hr,?_,?_⟩
    · change exp z.1 + exp z.2 ∈ Icc (1:ℝ) 4
      exact ⟨by linarith only [hR,hr₁],by linarith only [hR',hr₂]⟩
    simp only [transfer,mem_Ioo,add_sub_cancel_right]
    exact ⟨⟨by linarith only [hr.2,hr₁],by linarith only [hr.1,hR]⟩,hr.1⟩
  exact ⟨χ,K,⟨hφ.label,hφ.label_nonneg,hχ.mono fun _ h => h.1⟩,hχ.mono fun _ h => h.2⟩

variable {P : AngularProfile} {χ : ℝ × ℝ → ℝ} {B β N C : ℝ} {ν : CriticalState}

theorem integrated (ν : CriticalState) (hc : central P χ) (hβ : 0 ≤ β)
    (hC : 0 ≤ C) (hm : Measure.map transfer (labelLaw P.a P.b χ) ≤ ENNReal.ofReal C • volume)
    (N : ℝ) :
    (∫ z, Shoulder.anchorCost (planeEntropy ν) N (exp z.1) (exp z.2) β
        ∂labelLaw P.a P.b χ) ≤ C * ∫ z, Sweep.Anchor.amount (planeEntropy ν) N β z := by
  have h := planeStripEntropy ν
  have hi := integral_mono_measure hm (.of_forall (Sweep.Anchor.amount_nonneg (planeEntropy ν) N β))
    ((Sweep.Anchor.amount_integrable h N hβ).smul_measure ENNReal.ofReal_ne_top)
  rw [integral_map measurable_transfer.aemeasurable
    (Sweep.Anchor.amount_measurable h N hβ).aestronglyMeasurable,integral_smul_measure,
    ENNReal.toReal_ofReal hC,smul_eq_mul] at hi
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hi
  filter_upwards [hc] with z hz
  rw [Sweep.Anchor.amount,indicator_of_mem hz]
  simp only [transfer,add_sub_cancel_right]

end Anchor
end UniqueCFT.Selection.Loop
end
