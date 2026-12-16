module

public import UniqueCFT.Lattice.Loop.ContactState
public import UniqueCFT.Lattice.Loop.ContactExcavate

/-!
A transverse restriction of a corridor is still contracted about its
axis point. The restriction may vary independently of the two radii.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Board

open Set Metric Filter Narrow Curve Reverse Bornology
open scoped Topology

variable (p : Board) {c : ℝ} {o : Bool}

def lane (c : ℝ) (o : Bool) := p.channel o ∩ {z | |side p.m z| < c}

theorem lane_open (c : ℝ) (o : Bool) : IsOpen (p.lane c o) :=
  (p.channel_open o).inter (isOpen_lt (side_continuous _).abs continuous_const)

theorem lane_inhabited (hc : 0 < c) (o : Bool) : (p.lane c o).Nonempty :=
  ⟨p.anchor o,p.anchor_mem o,by rw [mem_ofPred_eq,p.anchor_side,abs_zero]; exact hc⟩

theorem lane_bound (c : ℝ) (ho : p.active o) : IsBounded (p.lane c o) :=
  (p.channel_bound ho).subset inter_subset_left

theorem lane_cover (c : ℝ) (ho : p.active o) : CurveCover (frontier (p.lane c o)) := by
  have hh : Wall (p.channel o) := (p.channel_cover ho).mono inter_subset_left
  exact (hh.inter ((lines_side _).abs.lt c)).cover
    fun _ hz => (p.bound_E (p.channel_hole ho hz.1).1).trans (by norm_num)

theorem lane_gap (c : ℝ) :
    Disjoint (closure (p.lane c false)) (closure (p.lane c true)) :=
  p.channel_gap.mono (closure_mono inter_subset_left) (closure_mono inter_subset_left)

theorem lane_inset (hc : 0 < c) (o : Bool) : Inset (p.lane c o) (p.anchor o) := by
  filter_upwards [p.channel_inset o,show ∀ᶠ s : ℝ in 𝓝[<] 1, s < 1 from self_mem_nhdsWithin,
    (eventually_gt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with s hm hs hp z hz
  have he : |side p.m z| ≤ c := by
    apply closure_minimal (show p.lane c o ⊆ {w | |side p.m w| ≤ c} from
      fun w hw => (show |side p.m w| < c from hw.2).le) (isClosed_le (side_continuous _).abs continuous_const) hz
  refine ⟨hm _ (closure_mono inter_subset_left hz),?_⟩
  have ha := p.anchor_side o
  rw [mem_ofPred_eq]
  unfold side at *
  rw [map_sub,map_smul,map_smul,Complex.sub_re,Complex.smul_re,Complex.smul_re,ha,
    smul_zero,sub_zero,smul_eq_mul,abs_mul,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left he hp.le).trans_lt (mul_lt_of_lt_one_left hc hs)

def lanes (c : ℝ) := if p.both then p.lane c false ∪ p.lane c true else p.lane c false

theorem lanes_eq (c : ℝ) : p.lanes c = p.channels ∩ {z | |side p.m z| < c} := by
  rw [lanes,channels]
  split
  · rw [union_inter_distrib_right]
    rfl
  rfl

private theorem restrict_closure {A B W : Set ℂ} (he : closure A = closure B)
    (ho : IsOpen W) : closure (A ∩ W) = closure (B ∩ W) := by
  have hs (U : Set ℂ) : closure U ⊆ closure (U ∩ W) ∪ Wᶜ := by
    apply closure_minimal _ (isClosed_closure.union ho.isClosed_compl)
    intro z hz
    by_cases hh : z ∈ W
    · exact Or.inl (subset_closure ⟨hz,hh⟩)
    exact Or.inr hh
  refine Subset.antisymm (closure_minimal ?_ isClosed_closure)
    (closure_minimal ?_ isClosed_closure)
  · exact fun _ hz => (hs B (he.subset (subset_closure hz.1))).resolve_right fun h => h hz.2
  exact fun _ hz => (hs A (he.symm.subset (subset_closure hz.1))).resolve_right fun h => h hz.2

theorem trimmed_interior (c : ℝ) :
    interior (p.trimmed c).hole = interior p.hole ∩ {z | |side p.m z| < c} := by
  have ho : IsOpen {z | |side p.m z| < c} := isOpen_lt (side_continuous _).abs continuous_const
  change interior (p.hole ∩ {z | |side p.m z| < c}) = _
  rw [interior_inter,ho.interior_eq]

theorem lanes_closure (c : ℝ) :
    closure (p.lanes c) = closure (interior (p.trimmed c).hole) := by
  rw [p.lanes_eq,p.trimmed_interior]
  exact restrict_closure p.channels_eq (isOpen_lt (side_continuous _).abs continuous_const)

theorem lanes_inside (c : ℝ) : p.lanes c ⊆ interior (p.trimmed c).hole := by
  rw [p.lanes_eq,p.trimmed_interior]
  exact inter_subset_inter p.channels_sub Subset.rfl

theorem lane_inside (c : ℝ) (ho : p.active o) : closure (p.lane c o) ⊆ p.E :=
  (closure_mono inter_subset_left).trans (p.channel_inside ho)

end UniqueCFT.Entropy.Sweep.ArcLoop.Board
end
