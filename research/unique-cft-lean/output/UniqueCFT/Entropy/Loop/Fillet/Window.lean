module

public import UniqueCFT.Entropy.Loop.Fillet.Arrival
import Mathlib.Tactic.Linarith

/-! The entries in a vertical band determine the full conditioned
history inside the observation rectangle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set MeasureTheory Filter TwoSided

variable {S : Finset Site → ℝ} {M : ℝ} {C A B : Set ℂ}

theorem restrict_compl (he : A ∩ C = B ∩ C) : Aᶜ ∩ C = Bᶜ ∩ C := by
  ext z
  have hi := Set.ext_iff.mp he z
  simp only [mem_inter_iff,mem_compl_iff] at hi ⊢
  tauto

theorem cutPressure_eq_of_inter (S : Finset Site → ℝ) (he : A ∩ C = B ∩ C) (z : ℂ) :
    cutPressure S C A z = cutPressure S C B z := by
  rw [cutPressure,cutPressure,he,restrict_compl he]

theorem cutEntropy_eq_of_inter (S : Finset Site → ℝ) (he : A ∩ C = B ∩ C) :
    cutEntropy S C A = cutEntropy S C B := by
  rw [cutEntropy,cutEntropy,he,restrict_compl he]

def incoming (S : Finset Site → ℝ) (f : ℝ → ℝ → ℝ) (a b l q H : ℝ) (z : ℂ) :=
  cutPressure S (W l q H) (under f (entry f a b l z)) z

namespace Path

variable {f : ℝ → ℝ → ℝ} {a b l q H : ℝ} {z : ℂ} (h : Path f a b)
include h

theorem inbound (t : ℝ) (ht : t ∈ Icc a b) : under f a ⊆ under f t :=
  fun z hz => lt_of_lt_of_le hz (h.increasing z.re (left_mem_Icc.mpr h.order) ht ht.1)

theorem onward (t : ℝ) (ht : t ∈ Icc a b) : under f t ⊆ under f b :=
  fun z hz => lt_of_lt_of_le hz (h.increasing z.re ht (right_mem_Icc.mpr h.order) ht.2)

theorem outside (hz : z ∈ under f b) (hn : z ∉ under f a) : z.re < 0 := by
  refine lt_of_not_ge fun hx => hn ?_
  change z.im < f a z.re
  rw [←h.right z.re hx]
  exact hz

theorem last_region (l q H : ℝ) :
    (under f a ∪ band f a b l) ∩ W l q H = under f b ∩ W l q H := by
  ext w
  refine and_congr_left fun hw => ⟨fun h' => ?_,fun hb => ?_⟩
  · exact h'.elim (fun h₀ => h.onward a (left_mem_Icc.mpr h.order) h₀) fun hp => hp.2.2
  exact or_iff_not_imp_left.mpr fun hn =>
    ⟨⟨hw.1,h.outside hb hn⟩,not_lt.mp hn,hb⟩

theorem region (hz : z ∈ band f a b l) (q H : ℝ) :
    history (band f a b l) (under f a) (entry f a b l) z ∩ W l q H =
      under f (entry f a b l z) ∩ W l q H := by
  have ht := (h.entry_mem hz).1
  ext w
  refine and_congr_left fun hw => ⟨fun h' => ?_,fun hb => ?_⟩
  · exact h'.elim (fun h₀ => h.inbound _ ht h₀) fun hp => (h.entry_lt hp.1 ht).mp hp.2
  apply or_iff_not_imp_left.mpr
  intro hn
  have ha := h.onward _ ht hb
  have hb' : w ∈ band f a b l := ⟨⟨hw.1,h.outside ha hn⟩,not_lt.mp hn,ha⟩
  exact ⟨hb',(h.entry_lt hb' ht).mpr hb⟩

theorem measurable_incoming (S : Finset Site → ℝ) (l q H : ℝ) :
    Measurable (incoming S f a b l q H) := by
  apply measurable_cutPressure S (window_W _ _ _)
  exact measurableSet_lt (Complex.measurable_im.comp measurable_snd)
    (h.measurable.comp (((h.measurable_entry _).comp measurable_fst).prodMk
      (Complex.measurable_re.comp measurable_snd)))

theorem sweep (hs : Submodular S) (ht : TranslationInvariant S) (hm : SiteBound S M)
    (hq : 0 < q) (hf : ∀ x, 0 ≤ f a x ∧ f b x < H) (l : ℝ) :
    cutEntropy S (W l q H) (under f b) - cutEntropy S (W l q H) (under f a) =
      ∫ z in band f a b l, incoming S f a b l q H z := by
  have hu : band f a b l ⊆ W l q H := by
    intro z hz
    exact ⟨hz.1.1,hz.1.2.trans hq,(abs_of_nonneg ((hf z.re).1.trans hz.2.1)).trans_lt
      (hz.2.2.trans (hf z.re).2)⟩
  have hw := window_W l q H
  have hd : Disjoint (band f a b l) (under f a) :=
    Set.disjoint_left.mpr fun _ hp he => (not_lt.mpr hp.2.1) he
  rw [←cutEntropy_eq_of_inter S (h.last_region l q H),
    cut_sweep hs ht hm ⟨h.strip _,hw.bounded.subset hu⟩ (h.below _) hd
      (h.measurable_entry l) (h.no_ties l) hw hu]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (h.strip l)] with z hz
  exact cutPressure_eq_of_inter S (h.region hz q H) z

end Path
end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
