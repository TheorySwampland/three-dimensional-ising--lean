module

public import UniqueCFT.Entropy.Inner.Far.Exchange
public import UniqueCFT.Entropy.Inner.Far.Track

/-! The two-sided chain on the bounded column has a fixed endpoint
cost. The two corresponding windows always contain opposite parts of
the selected motion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far.Column

open Set MeasureTheory Polygon

def future (g : Column) (r p : ℝ) := g.D r ∪ (g.U r \ g.top r p)

def bill (S : Finset Site → ℝ) (g : Column) (r : ℝ) (z : ℂ) :=
  rootCost S (g.history r (clock r z)) z + rootCost S (g.future r (clock r z)) z

def billCost (S : Finset Site → ℝ) (g : Column) (r : ℝ) :=
  average S (g.U r ∪ g.B r) + average S (g.U r ∪ g.D r) -
    average S (g.B r) - average S (g.D r)

variable {S : Finset Site → ℝ} {M r p : ℝ} {g : Column}

theorem window_future (g : Column) (r p : ℝ) : Window (g.future r p) :=
  (g.window_D r).union ⟨(g.window_U r).measurable.diff (g.measurable_top r p),
    (g.window_U r).bounded.subset sdiff_subset⟩

theorem moving_front (g : Column) (r : ℝ) :
    Moving (fun z => g.U r ∩ g.top r (clock r z)) := by
  refine ⟨fun z => ⟨(g.window_U r).measurable.inter (g.measurable_top _ _),
    (g.window_U r).bounded.subset inter_subset_left⟩,?_⟩
  exact (measurable_snd (g.window_U r).measurable).inter
    ((((clock_continuous r).measurable.comp measurable_fst).prodMk measurable_snd) (g.top_graph r))

theorem future_eq (g : Column) (r p : ℝ) :
    g.D r ∪ (g.U r \ (g.U r ∩ g.top r p)) = g.future r p := by
  unfold future
  ext z
  simp only [mem_union,mem_inter_iff,Set.mem_sdiff]
  tauto

theorem moving_future (g : Column) (r : ℝ) :
    Moving (fun z => g.future r (clock r z)) := by
  simpa only [future_eq] using
    ((Moving.const (g.window_D r)).union ((Moving.const (g.window_U r)).diff (g.moving_front r)))

theorem bill_bound (h : SiteBound S M) (g : Column) (r : ℝ) (z : ℂ) :
    |bill S g r z| ≤ 2*M := by
  rw [bill,two_mul]
  exact (abs_add_le _ _).trans (add_le_add (rootCost_bound h _ _) (rootCost_bound h _ _))

namespace Valid
variable (h : g.Valid)
include h

theorem moving_history (r : ℝ) : Moving (fun z => g.history r (clock r z)) :=
  (Moving.const (h.window_B r)).union (g.moving_front r)

theorem bill_measurable (S : Finset Site → ℝ) (r : ℝ) : Measurable (bill S g r) :=
  (measurable_rootCost S (h.moving_history r).graph measurable_id).add
    (measurable_rootCost S (g.moving_future r).graph measurable_id)

theorem track_bill (hs : StripEntropy S M) (he : ExteriorDecay S) (hr : r ∈ Icc g.N (2*g.N)) :
    (∫ z in g.track r, bill S g r z) ≤ billCost S g r := by
  have h₁ : Disjoint (g.B r) (g.D r) := disjoint_left.mpr fun _ hz hd =>
    hd.2 (h.top_mono r h.depth_pos.le hz.1.2)
  have h₂ : Disjoint (g.U r) (g.D r) :=
    disjoint_left.mpr fun _ hz hd => hd.2 hz.1.1.2
  have h₃ : Disjoint (g.U r) (g.B r) :=
    disjoint_left.mpr fun _ hz hb => hz.1.2 hb.1.2
  have ht := (g.moving_front r).weak_mean hs he (h.window_B r) (g.window_D r) (g.window_U r)
    (h.window_track hr) h₁ h₂ h₃ (clock r) (h.ae_track hr) (h.track_subset hr)
    (fun _ _ => inter_subset_left) (fun z hz h' =>
      lt_irrefl _ (((h.track_entry hr hz).2.2 _ (h.track_entry hr hz).1.2.le).mp h'.2))
    (fun _ hz _ hw hw' =>
      ⟨⟨h.track_subset hr hz,((h.track_entry hr hz).2.2 _ (h.track_entry hr hw).1.2.le).mpr hw'⟩,
        inter_subset_inter (Subset.refl _) (h.top_mono _ hw'.le)⟩)
  simp only [future_eq] at ht
  exact ht

end Valid
end UniqueCFT.Entropy.Sweep.Inner.Far.Column
end
