module

public import UniqueCFT.Entropy.Inner.Far.Mean
public import UniqueCFT.Entropy.Inner.Far.Arm
public import UniqueCFT.Entropy.Inner.Null
import Mathlib.Tactic.Linarith

/-! The two-wing inequality at all scales between two arbitrary radii.
Wings are compared only through their inclusion and their common disk.
The faces of a wing need no smoothness. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open MeasureTheory Set Filter Metric

def layer (s t : ℝ) : Set ℂ := ball 0 t \ ball 0 s

theorem window_layer (s t : ℝ) : Window (layer s t) :=
  (window_ball _ _).sdiff (window_ball _ _)

variable {s t m M : ℝ} {S : Finset Site → ℝ} {P R : ℝ → Set ℂ}

theorem layer_iff {z : ℂ} : z ∈ layer s t ↔ ‖z‖ ∈ Ico s t := by
  rw [layer,Set.mem_sdiff,mem_ball,mem_ball,dist_zero_right,not_lt,and_comm]
  rfl

theorem layer_distinct (hs : 0 < s) (t : ℝ) :
    ∀ᵐ ω ∂law, InjOn (fun i => ‖position ω i‖) (sites ω (layer s t)) := by
  let E := {p : ℂ × ℂ | ‖p.2‖ = ‖p.1‖}
  have hm : MeasurableSet E := measurableSet_eq_fun measurable_snd.norm measurable_fst.norm
  have h (z) (hz : z ∈ layer s t) (w : ℂ) (hw : w ≠ 0) :
      {a : Circle | (z, rotation a w + z) ∈ E}.Finite :=
    finite_shift_circle hw (norm_pos_iff.mp (hs.trans_le (layer_iff.mp hz).1)) ‖z‖
  filter_upwards [ae_distinct_pairs (window_layer _ _) hm h] with ω hω
  intro i hi j _ he
  exact by_contradiction fun e => hω i hi j (Ne.symm e) he.symm

theorem radial_entry (h : Submodular S) (hs : 0 < s) (ht : s ≤ t)
    (hP : ∀ r, Window (P r)) (hR : ∀ r, Window (R r))
    (he : ∀ r, 0 ≤ r → P r ∩ R r = ball 0 r)
    (hp : ∀ ⦃u v⦄, 0 ≤ u → u ≤ v → P u ⊆ P v)
    (hr : ∀ ⦃u v⦄, 0 ≤ u → u ≤ v → R u ⊆ R v)
    (ω : Circle × ℂ) (hi : InjOn (fun i => ‖position ω i‖) (sites ω (layer s t))) :
    (∑ i ∈ sites ω (layer s t),
      entry S i (sites ω (P ‖position ω i‖)) (sites ω (R ‖position ω i‖))) ≤
        gap S (sites ω (P t)) (sites ω (R t)) := by
  have hl (i) (hit : i ∈ sites ω (layer s t)) : ‖position ω i‖ ∈ Ico s t :=
    layer_iff.mp ((mem_sites (window_layer _ _).bounded).mp hit)
  apply entry_sum_le (B := sites ω (ball 0 s)) h hi
  · rw [← sites_inter (hP t).bounded (hR t).bounded,he t (hs.le.trans ht),layer,
      sites_sdiff isBounded_ball isBounded_ball, Finset.union_sdiff_of_subset
        (sites_mono isBounded_ball (ball_subset_ball ht) ω)]
  · intro i hit
    rw [← sites_inter (hP _).bounded (hR _).bounded, he _ (norm_nonneg _)]
    ext j
    rw [Finset.mem_union,earlier,Finset.mem_filter,mem_sites (window_layer _ _).bounded,
      layer_iff,mem_sites isBounded_ball,mem_sites isBounded_ball,mem_ball,mem_ball,dist_zero_right]
    rcases lt_or_ge ‖position ω j‖ s with hj|hj
    · exact iff_of_true (Or.inl hj) (hj.trans_le (hl i hit).1)
    exact ⟨fun H => (H.resolve_left (not_lt.mpr hj)).2,
      fun H => Or.inr ⟨⟨hj,H.trans (hl i hit).2⟩,H⟩⟩
  · intro i hit
    have ht' := (hl i hit).2.le
    exact ⟨sites_mono (hP _).bounded (hp (norm_nonneg _) ht') ω,
      sites_mono (hR _).bounded (hr (norm_nonneg _) ht') ω⟩
  · intro i _ j _ hij
    exact ⟨sites_mono (hP _).bounded (hp (norm_nonneg _) hij.le) ω,
      sites_mono (hR _).bounded (hr (norm_nonneg _) hij.le) ω⟩

theorem layer_price (h : StripEntropy S M) (hs : 0 < s) (ht : s ≤ t)
    (hm : 0 ≤ m) (ξ w l : ℝ) :
    (∫ z in layer s t, fourPrice S (back m ξ ‖z‖) (outgoing m ξ w l ‖z‖) z) ≤
      meanGap S (back m ξ t) (outgoing m ξ w l t) := by
  have hP := Moving.compose (window_back m ξ) (back_graph m ξ) measurable_norm
  have hR := Moving.compose (window_outgoing m ξ w l) (outgoing_graph m ξ w l) measurable_norm
  refine hP.four_mean hR h (window_back _ _ _) (window_outgoing _ _ _ _ _)
    (window_layer _ _) ?_
  filter_upwards [layer_distinct hs t] with ω hi
  exact radial_entry h.submod hs ht (window_back m ξ) (window_outgoing m ξ w l)
    (back_outgoing hm ξ w l) (fun _ _ => back_mono hm ξ) (fun _ _ => outgoing_mono hm ξ w l)
    ω hi

end UniqueCFT.Entropy.Sweep.Inner.Far
end
