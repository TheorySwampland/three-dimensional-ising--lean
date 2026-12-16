module

public import UniqueCFT.Entropy.Strip.Rate
public import UniqueCFT.Entropy.SweepExterior
public import UniqueCFT.Entropy.Partition.Sample

/-! The information retained by joining two pairs of windows on a
common lattice. The only losses are the correlations on each side
between the new window and the preceding windows. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set MeasureTheory Filter
open scoped Topology

open Partition

variable {S : Finset Site → ℝ} {b : ℝ} {A B U V : Set ℂ}

theorem StripEntropy.mutual_nonneg (h : StripEntropy S b) (ha : Window A) (hb : Window B) :
    0 ≤ mutualCost S A B := by
  rw [mutualCost, sub_nonneg]
  exact (le_add_of_nonneg_left (average_nonneg h.nonneg (A ∩ B))).trans
    (average_submodular h.submod ha hb)

theorem StripEntropy.mutual_mono (h : StripEntropy S b)
    (ha : Window A) (hb : Window B) (hu : Window U) (hv : Window V)
    (hau : A ⊆ U) (hbv : B ⊆ V) (hd : Disjoint U V) :
    mutualCost S A B ≤ mutualCost S U V := by
  obtain ⟨h₁, he⟩ := sampleInfo_average h.empty ha hb
  obtain ⟨h₂, hf⟩ := sampleInfo_average h.empty hu hv
  rw [mutualCost, mutualCost, ← he, ← hf]
  refine integral_mono h₁ h₂ fun ω => ?_
  exact h.submod.cmi_mono (sites_mono hu.bounded hau ω) (sites_mono hv.bounded hbv ω)
    (sites_disjoint hu hv hd ω)

/-- A two-block information identity. This step imposes no independence
or separation hypotheses. -/
theorem mutual_join_identity (S : Finset Site → ℝ) (A B U V : Set ℂ) :
    mutualCost S (A ∪ U) (B ∪ V) =
      mutualCost S A B + mutualCost S U V - mutualCost S A U - mutualCost S B V +
        mutualCost S (A ∪ B) (U ∪ V) := by
  simp only [mutualCost]
  rw [show (A ∪ U) ∪ (B ∪ V) = (A ∪ B) ∪ (U ∪ V) by ac_rfl]
  ring

theorem StripEntropy.mutual_join_le (h : StripEntropy S b)
    (ha : Window A) (hb : Window B) (hu : Window U) (hv : Window V) :
    mutualCost S A B + mutualCost S U V - mutualCost S A U - mutualCost S B V ≤
      mutualCost S (A ∪ U) (B ∪ V) := by
  rw [mutual_join_identity]
  exact le_add_of_nonneg_right (h.mutual_nonneg (ha.union hb) (hu.union hv))

theorem mutual_translate (hs : TranslationInvariant S)
    (ha : Window A) (hb : Window B) (hu : Window U) (hv : Window V) (t : ℂ)
    (he : ∀ z, z ∈ A ↔ t + z ∈ U) (hf : ∀ z, z ∈ B ↔ t + z ∈ V) :
    mutualCost S A B = mutualCost S U V := by
  rw [mutualCost, mutualCost, average_translate hs hu ha t he, average_translate hs hv hb t hf,
    average_translate hs (hu.union hv) (ha.union hb) t (fun z => or_congr (he z) (hf z))]

theorem strip_disjoint {D w L : ℝ} (hw : 0 ≤ w) :
    Disjoint (band (-D) 0 L) (band w (w + D) L) := by
  refine Set.disjoint_left.mpr ?_
  rintro z ⟨_, hz, _⟩ ⟨hu, _⟩
  exact not_lt_of_ge hw (hu.trans hz)

theorem StripEntropy.stripMI_nonneg (h : StripEntropy S b) (D L w : ℝ) :
    0 ≤ stripMI S D L w :=
  h.mutual_nonneg (window_band _ _ _) (window_band _ _ _)

theorem StripEntropy.stripMI_mono (h : StripEntropy S b) {D D' L L' w : ℝ}
    (hD : D ≤ D') (hL : L ≤ L') (hw : 0 ≤ w) :
    stripMI S D L w ≤ stripMI S D' L' w := by
  refine h.mutual_mono (window_band _ _ _) (window_band _ _ _) (window_band _ _ _)
    (window_band _ _ _) ?_ ?_ (strip_disjoint hw)
  · rintro z ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨(neg_le_neg hD).trans_lt h₁, h₂, h₃, h₄.trans_le hL⟩
  · rintro z ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨h₁, h₂.trans_le (add_le_add_right hD _), h₃, h₄.trans_le hL⟩

end UniqueCFT.Entropy.Sweep
end
