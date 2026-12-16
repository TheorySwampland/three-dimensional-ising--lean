module

public import UniqueCFT.Entropy.Curve.PinChain
public import UniqueCFT.Entropy.Curve.Lower
public import UniqueCFT.Lattice.PlaneCut
import UniqueCFT.Lattice.ContactTransfer.Margin

/-! Removing part of a common measured region changes both the quantum
and measured readings by at most the same power of the band width.
The estimate also controls the direct information of the deleted record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open MeasureTheory Set Filter Record Narrow
open QFTModel.Ising3D (CriticalState)

structure BandCut (Γ : Set ℂ) (D δ : ℝ) (P Q A Y : Set ℂ) : Prop where
  windows : Windows P A Y
  retained : Window Q
  inside : Q ⊆ P
  band : P \ Q ⊆ Metric.thickening δ Γ
  far : ∀ x ∈ A ∪ Y, ∀ z ∈ Γ, D ≤ dist x z

structure BandError (S : Finset Site → Finset Site → ℝ) (N : ℝ)
    (P Q A Y : Set ℂ) (r : ℝ) : Prop where
  quantum : |pinReading S N P ∅ A Y - pinReading S N Q ∅ A Y| ≤ r
  classical : |readReading S N P A Y - readReading S N Q A Y| ≤ r
  deleted : readReading S N Q A P ≤ r

variable {Γ P Q A Y : Set ℂ} {D δ η C β N : ℝ}

private theorem scaled_empty (N : ℝ) (ω : Circle × ℂ) : sites ω (magnify N ∅) = ∅ := by
  rw [magnify,image_empty]
  ext i
  simp only [mem_sites Bornology.isBounded_empty,notMem_empty,Finset.notMem_empty]

private theorem scaled_union (hN : 0 < N) (hp : Window P) (hq : Window Q) (ω : Circle × ℂ) :
    sites ω (magnify N (P ∪ Q)) = sites ω (magnify N P) ∪ sites ω (magnify N Q) := by
  rw [magnify,image_union]
  exact sites_union (hp.magnify hN).bounded (hq.magnify hN).bounded ω

theorem BandCut.site_cut (h : BandCut Γ D δ P Q A Y) (hN : 0 < N) (ω : Circle × ℂ) :
    RecordCut Γ D δ N⁻¹ ω (sites ω (magnify N P)) (sites ω (magnify N A))
      (sites ω (magnify N Y)) (sites ω (magnify N Q)) ∅
      (sites ω (magnify N P) \ sites ω (magnify N Q)) := by
  have hi := h.windows
  have he := (hi.base_window.magnify hN)
  have ha := (hi.left_window.magnify hN)
  have hy := (hi.right_window.magnify hN)
  have hq := (h.retained.magnify hN)
  have hm : sites ω (magnify N Q) ⊆ sites ω (magnify N P) :=
    sites_mono he.bounded (image_mono h.inside) ω
  refine ⟨?_,?_,sites_disjoint he ha (scaled_disjoint hN hi.base_left) ω,
    sites_disjoint he hy (scaled_disjoint hN hi.base_right) ω,
    sites_disjoint ha hy (scaled_disjoint hN hi.gap) ω,?_,?_⟩
  · rw [Finset.union_empty,Finset.union_sdiff_of_subset hm]
  · rw [Finset.union_empty]
    exact disjoint_sdiff_self_right
  · intro i hi
    rw [Finset.mem_sdiff,mem_sites he.bounded,mem_sites hq.bounded,
      ContactTransfer.mem_magnify_iff hN,ContactTransfer.mem_magnify_iff hN] at hi
    exact h.band hi
  · intro j hj
    rw [Finset.mem_union,mem_sites ha.bounded,mem_sites hy.bounded,
      ContactTransfer.mem_magnify_iff hN,ContactTransfer.mem_magnify_iff hN] at hj
    exact h.far _ hj

private theorem abs_mean_sub_le {f g : Circle × ℂ → ℝ} {r : ℝ}
    (hf : Integrable f law) (hg : Integrable g law) (h : ∀ ω, |f ω - g ω| ≤ r) :
    |(∫ ω, f ω ∂law) - ∫ ω, g ω ∂law| ≤ r := by
  rw [← integral_sub hf hg]
  apply abs_integral_le_integral_abs.trans
  simpa using integral_mono (hf.sub hg).abs (integrable_const r) h

theorem BandCut.error (h : BandCut Γ D δ P Q A Y) (ν : CriticalState)
    (hb : BandGain Γ D η C β) (hN : 0 < N) (hδ : 0 ≤ δ) (hs : δ + N⁻¹ ≤ η) :
    BandError (Pinned.regionProfile (planeLaw ν)) N P Q A Y (C * (δ + N⁻¹) ^ β) := by
  have hp := h.windows.base_window
  have hq := h.retained
  have ha := h.windows.left_window
  have hy := h.windows.right_window
  have hn := inv_pos.mpr hN
  constructor
  · apply abs_mean_sub_le (pinSample_integrable _ hN hp window_empty ha hy)
      (pinSample_integrable _ hN hq window_empty ha hy)
    intro ω
    have he := hb.abs_info_drop ν (h.site_cut hN ω) hn hδ hs
    simpa only [pinSample,sample,scaled_empty,Partition.info,Finset.union_empty] using he
  · apply abs_mean_sub_le (readSample_integrable _ hN hp ha hy) (readSample_integrable _ hN hq ha hy)
    intro ω
    have he := hb.abs_gain_drop ν (h.site_cut hN ω) hn hδ hs
    simpa only [readSample,scaled_union hN hp hy,scaled_union hN hq hy,Finset.union_empty] using he
  · have he (ω : Circle × ℂ) : readSample (Pinned.regionProfile (planeLaw ν)) N Q A P ω ≤
        C * (δ + N⁻¹) ^ β := by
      have hc := h.site_cut hN ω
      have hA := hc.union.symm ▸ hc.left
      have hg := hb.eventual_gain hc.split hA hn hδ hs hc.band
        (fun j hj => hc.far j (Finset.mem_union_left _ hj))
      have ht := planeProfile_drop_le_of_gain ν hc.split hA hg
      rw [hc.union,Finset.union_empty] at ht
      rwa [readSample,union_eq_self_of_subset_left h.inside]
    simpa only [readReading,integral_const,probReal_univ,one_smul] using
      integral_mono (readSample_integrable _ hN hq ha hp) (integrable_const _) he

end UniqueCFT.Entropy.Sweep.Curve
end
