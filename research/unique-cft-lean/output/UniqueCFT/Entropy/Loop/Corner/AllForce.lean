module

public import UniqueCFT.Entropy.Loop.Corner.AllCompare
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! Recover the isolated horizontal pressure at every acute angle.
A missing value would force strict inequality on a whole interval to
its left, contradicting agreement at almost every angle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open Set MeasureTheory Real TwoSided Inner.Polygon Filter
open scoped Topology

variable {S : Finset Site → ℝ} {M s β γ y x : ℝ}


private theorem recover_left {f g : ℝ → ℝ}
    (hc : Continuous g) (hm : MonotoneOn f (Ioo 0 (π/2)))
    (hd : ∀ᵐ u ∂volume.restrict (Ioo 0 (π/2)), g u = f u)
    (hb : β ∈ Ioo 0 (π/2)) : g β ≤ f β := by
  by_contra! h
  have hv : {u | f β < g u} ∈ 𝓝 β :=
    (isOpen_lt continuous_const hc).mem_nhds h
  obtain ⟨a,ha,hu⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds hv)
  have hs : Ioo (max 0 a) β ⊆ Ioo 0 (π/2) :=
    fun _ hx => ⟨(le_max_left _ _).trans_lt hx.1,hx.2.trans hb.2⟩
  have hx : volume (Ioo (max 0 a) β) ≠ 0 := by simpa using (max_lt hb.1 ha)
  obtain ⟨u,hu',he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hx
    (ae_restrict_of_ae_restrict_of_subset hs hd)
  have hh : f β < g u := hu ⟨(le_max_right _ _).trans_lt hu'.1,hu'.2⟩
  exact hh.not_ge (he.trans_le (hm (hs hu') hb hu'.2.le))

theorem all_force (h : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hs : 0 < s)
    (hl : ∀ γ ∈ Ioo 0 (π/2),
      IntegrableOn (fun y => rootCost S (left s γ) (-point s γ y)) (Ioi 0) ∧
      (∫ y in Ioi (0:ℝ), rootCost S (left s γ) (-point s γ y)) =
        stripCeiling S / 2 * (1-cos γ))
    (hd : ∀ᵐ γ ∂volume.restrict (Ioo 0 (π/2)), ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)),
      rootCost S (left s γ) (-point s γ y) = pressure S (left s γ) (-point s γ y))
    (hb : β ∈ Ioo 0 (π/2)) :
    IntegrableOn (fun y => pressure S (left s β) (-point s β y)) (Ioi 0) ∧
    (∫ y in Ioi (0:ℝ), pressure S (left s β) (-point s β y)) =
      stripCeiling S / 2 * (1-cos β) := by
  let f (u : ℝ) := ∫ y in Ioi (0:ℝ), leftReading S s u y
  let g (u : ℝ) := stripCeiling S / 2 * (1-cos u)
  have hi (u : ℝ) (hu : u ∈ Ioo 0 (π/2)) :=
    leftReading_integrable h he hu (hl u hu).1
  have hm : MonotoneOn f (Ioo 0 (π/2)) :=
    fun u hu v hv huv => leftReading_mono h hf hs.le hu hv huv (hi u hu) (hi v hv)
  have hh : ∀ᵐ u ∂volume.restrict (Ioo 0 (π/2)), g u = f u := by
    filter_upwards [hd,ae_restrict_mem measurableSet_Ioo] with u hu hit
    exact (hl u hit).2.symm.trans (integral_congr_ae hu)
  refine ⟨hi β hb,le_antisymm ?_ (recover_left (g := g) (by unfold g; fun_prop) hm hh hb)⟩
  exact (integral_mono (hi β hb) (hl β hb).1 (leftReading_le h he s β)).trans_eq (hl β hb).2

theorem unitForce (h : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S)
    (hl : ∀ s, 0 < s → ∀ γ ∈ Ioo 0 (π/2),
      IntegrableOn (fun y => rootCost S (left s γ) (-point s γ y)) (Ioi 0) ∧
      (∫ y in Ioi (0:ℝ), rootCost S (left s γ) (-point s γ y)) =
        stripCeiling S / 2 * (1-cos γ))
    (hd : ∀ s, 0 < s → ∀ᵐ γ ∂volume.restrict (Ioo 0 (π/2)), ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)),
      rootCost S (left s γ) (-point s γ y) = pressure S (left s γ) (-point s γ y)) :
    Fillet.UnitForce S (1/2) := by
  intro s hs β hb
  have ht : β ∈ Ioo 0 (π/2) := ⟨hb.1,by linarith only [hb.2,pi_gt_three]⟩
  obtain ⟨hi,hj⟩ := all_force h hf he hs (hl s hs) (hd s hs) ht
  exact ⟨hi,hj,fun y _ => leftReading_nonneg h ht s y⟩

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
