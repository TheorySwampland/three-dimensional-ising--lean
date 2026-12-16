module

public import UniqueCFT.Lattice.Loop.Corner.Pivot
public import UniqueCFT.Entropy.Loop.Corner.PivotChange
public import UniqueCFT.Entropy.Loop.Corner.PivotIntegral
public import UniqueCFT.Entropy.Loop.Corner.PivotVanish
public import UniqueCFT.Lattice.Mutual.Exterior
public import UniqueCFT.Lattice.Strip.Entropy
import Mathlib.Tactic.Linarith

/-! The fixed-endpoint sweep forces the one-sided and symmetric
pressures of the critical Ising plane to agree almost everywhere.
This includes zero radius and every fixed positive radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner.Pivot

open QFTModel.Ising3D Real MeasureTheory Set Filter TwoSided

variable {M s A T : ℝ} {S : Finset Site → ℝ}

theorem strip_bound (h : StripEntropy S M) (he : ExteriorDecay S) (hs : 0 ≤ s)
    (ht : 4*s < T) (ha : 2*A ≤ T) {B : ℝ}
    (hu : ∀ ω, sample S T (pivotHeight s T 0) (pivotHeight s T (π/2)) ω ≤ B) :
    (∫ x in Ioo (-A) A, ∫ β in Ioo 0 (π/2), gap S s x β) ≤ 4/T * B := by
  have hi := integrable_sample (endpoints_fit hs ht) (measurable_pivotHeight _ _ _)
    (measurable_pivotHeight _ _ _) S
  have hb := (integral_mono hi (integrable_const B) hu).trans_eq
    (show (∫ _ : Circle × ℂ, B ∂law) = B by simp)
  have hp : 0 < T := by linarith only [hs,ht]
  have hv := Pivot.change hs ht ha (measurable_cost S hs ht) (cost_nonneg h he s T)
    (fun z => (le_abs_self _).trans (cost_bound h.site s T z)) (integrable_cost h hs ht)
  refine le_trans (le_of_eq ?_) (hv.trans (mul_le_mul_of_nonneg_left
    ((integral_cost h he hs ht).trans hb) (div_nonneg (by norm_num) hp.le)))
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx =>
    setIntegral_congr_fun measurableSet_Ioo fun β hβ => ?_
  rw [cost_eq S hs ht ((abs_lt.mpr hx).trans_le (by linarith only [ha,hp]))
    (Ioo_subset_Ico_self hβ),defect_graph]

theorem strip_zero (ν : CriticalState) (h : StripEntropy (planeEntropy ν) M)
    (he : ExteriorDecay (planeEntropy ν)) (hs : 0 ≤ s) (A : ℝ) :
    (∫ x in Ioo (-A) A, ∫ β in Ioo 0 (π/2), gap (planeEntropy ν) s x β) = 0 := by
  obtain ⟨C,_,hu⟩ := exists_bound ν
  refine le_antisymm (ge_of_tendsto (tendsto_bound C) ?_)
    (integral_nonneg fun x => integral_nonneg fun β => gap_nonneg h he s x β)
  filter_upwards [eventually_gt_atTop (4*s),eventually_ge_atTop (2*A)] with T ht ha
  exact strip_bound h he hs ht ha (hu (by linarith only [ht,hs]) (endpoints_fit hs ht))

theorem graph_eq (ν : CriticalState) (h : StripEntropy (planeEntropy ν) M)
    (he : ExteriorDecay (planeEntropy ν)) (hs : 0 ≤ s) :
    ∀ᵐ β ∂volume.restrict (Ioo 0 (π/2)), ∀ᵐ x : ℝ,
      inside (planeEntropy ν) (graph s β) (Complex.mk (-profile s β x) (-x)) =
        pressure (planeEntropy ν) (graph s β) (Complex.mk (-profile s β x) (-x)) :=
  ae_gap_of_integral h he (strip_zero ν h he hs)

theorem plane_graph_eq (ν : CriticalState) (hs : 0 ≤ s) :
    ∀ᵐ β ∂volume.restrict (Ioo 0 (π/2)), ∀ᵐ x : ℝ,
      inside (planeEntropy ν) (graph s β) (Complex.mk (-profile s β x) (-x)) =
        pressure (planeEntropy ν) (graph s β) (Complex.mk (-profile s β x) (-x)) :=
  graph_eq ν (planeStripEntropy ν) (planeExteriorDecay ν) hs

end UniqueCFT.Entropy.Sweep.Shoulder.Corner.Pivot
end
