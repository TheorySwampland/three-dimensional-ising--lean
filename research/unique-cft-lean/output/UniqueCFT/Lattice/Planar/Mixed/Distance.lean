module

public import UniqueCFT.Lattice.Planar.Mixed.Net
public import UniqueCFT.Lattice.Narrow.Distance
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith

/-! Moving a mixed interface by a continuous distance threshold.
A positive constant threshold needs no extra seam assumption, since
bounded distance levels are rectifiably covered. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.PlanePartition

open Set Narrow Metric Bornology

variable {U V W : Set ℂ} {s t : ℝ} {c d : ℂ → ℝ}

def grow (U V : Set ℂ) (c : ℂ → ℝ) :=
  U ∪ {z ∈ V | infDist z U < c z}

def rest (U V : Set ℂ) (c : ℂ → ℝ) :=
  {z ∈ V | c z < infDist z U}

def level (U V : Set ℂ) (c : ℂ → ℝ) :=
  {z ∈ V | infDist z U = c z}

theorem grow_mono (U V : Set ℂ) (h : c ≤ d) : grow U V c ⊆ grow U V d := by
  rintro z (hz|⟨hz,hh⟩)
  · exact .inl hz
  exact .inr ⟨hz,hh.trans_le (h _)⟩

theorem rest_anti (U V : Set ℂ) (h : c ≤ d) : rest U V d ⊆ rest U V c :=
  fun _ hz => ⟨hz.1,(h _).trans_lt hz.2⟩

theorem grow_zero (U V : Set ℂ) : grow U V 0 = U := by
  ext z
  simp [grow,not_lt.mpr infDist_nonneg]

theorem infDist_pos (h : PlanePartition U W V) (hn : U.Nonempty) {z : ℂ} (hz : z ∈ V) :
    0 < infDist z U :=
  (infDist_pos_iff_notMem_closure hn).mp fun he =>
    (closure_minimal (show U ⊆ Vᶜ from disjoint_left.mp h.left_right) h.right.isClosed_compl he) hz

theorem rest_zero (h : PlanePartition U W V) (hn : U.Nonempty) : rest U V 0 = V :=
  Subset.antisymm (fun _ hz => hz.1) (fun _ hz => ⟨hz,h.infDist_pos hn hz⟩)

private theorem side_frontier (ho : IsOpen U) (hw : IsOpen W) (hv : IsOpen V)
    (hd : Disjoint U W) (he : Disjoint U V) :
    frontier U ⊆ ((U ∪ W) ∪ V)ᶜ := by
  rw [frontier,ho.interior_eq]
  rintro z ⟨hz,hn⟩ ((hu|hw')|hv')
  · exact hn hu
  · exact closure_minimal (show U ⊆ Wᶜ from disjoint_left.mp hd) hw.isClosed_compl hz hw'
  exact closure_minimal (show U ⊆ Vᶜ from disjoint_left.mp he) hv.isClosed_compl hz hv'

theorem deform (h : PlanePartition U W V) (hc : Continuous c)
    (hl : CurveCover (level U V c)) : PlanePartition (grow U V c) W (rest U V c) := by
  have hu : IsOpen (grow U V c) :=
    h.left.union (h.right.inter (isOpen_lt (continuous_infDist_pt U) hc))
  have hv : IsOpen (rest U V c) := h.right.inter (isOpen_lt hc (continuous_infDist_pt U))
  have ha : Disjoint (grow U V c) W := by
    refine disjoint_left.mpr ?_
    rintro z (hz|hz) hw
    · exact disjoint_left.mp h.left_center hz hw
    exact disjoint_left.mp h.center_right hw hz.1
  have hb : Disjoint (grow U V c) (rest U V c) := by
    refine disjoint_left.mpr ?_
    rintro z (hz|hz) hh
    · exact disjoint_left.mp h.left_right hz hh.1
    exact hz.2.not_gt hh.2
  have hd : Disjoint W (rest U V c) := h.center_right.mono_right (fun _ hz => hz.1)
  have hs : CurveCover ((grow U V c ∪ W) ∪ rest U V c)ᶜ := by
    apply (h.seam.union hl).mono
    intro z hz
    by_cases he : z ∈ V
    · exact .inr ⟨he,le_antisymm (le_of_not_gt fun hi => hz (.inr ⟨he,hi⟩))
        (le_of_not_gt fun hi => hz (.inl (.inl (.inr ⟨he,hi⟩))))⟩
    refine .inl ?_
    rintro ((hu'|hw')|hv')
    · exact hz (.inl (.inl (.inl hu')))
    · exact hz (.inl (.inr hw'))
    exact he hv'
  refine ⟨hu,h.center,hv,ha,hb,hd,hs.mono (side_frontier hu h.center hv ha hb),
    h.center_curve,?_,hs⟩
  have hk := side_frontier hv h.center hu hd.symm hb.symm
  rw [union_comm (rest U V c) W,union_comm (W ∪ rest U V c),←union_assoc] at hk
  exact hs.mono hk

theorem distance (h : PlanePartition U W V) (hn : U.Nonempty)
    (hb : IsBounded U ∨ IsBounded V) (ht : 0 < t) :
    PlanePartition (grow U V (fun _ => t)) W (rest U V (fun _ => t)) := by
  apply h.deform continuous_const
  apply CurveCover.distance (A := level U V (fun _ => t)) (t := t) (U := U) _ ht (fun _ hz => hz.2)
  rcases hb with hb|hb
  · apply (hb.thickening (δ := t+1)).subset
    intro z hz
    exact (mem_thickening_iff_infDist_lt hn).mpr (hz.2.trans_lt (lt_add_one _))
  exact hb.subset (fun _ hz => hz.1)

theorem distance_buffer (U V : Set ℂ) (hn : U.Nonempty)
    (hb : IsBounded U ∨ IsBounded V) (hs : 0 ≤ s) (ht : s < t) :
    (IsBounded (grow U V (fun _ => s)) ∨ IsBounded (rest U V (fun _ => t))) ∧
    grow U V (fun _ => s) ⊆ grow U V (fun _ => t) ∧
    rest U V (fun _ => t) ⊆ rest U V (fun _ => s) ∧
    Disjoint (closure (grow U V (fun _ => s))) (closure (rest U V (fun _ => t))) := by
  refine ⟨?_,grow_mono _ _ (fun _ => ht.le),rest_anti _ _ (fun _ => ht.le),?_⟩
  · rcases hb with hb|hb
    · exact .inl ((hb.union (hb.thickening (δ := s))).subset (union_subset_union Subset.rfl
        (fun _ hz => (mem_thickening_iff_infDist_lt hn).mpr hz.2)))
    exact .inr (hb.subset (fun _ hz => hz.1))
  have hl : closure (grow U V (fun _ => s)) ⊆ {z | infDist z U ≤ s} := by
    refine closure_minimal ?_ (isClosed_le (continuous_infDist_pt U) continuous_const)
    rintro z (hz|hz)
    · exact (infDist_zero_of_mem hz).trans_le hs
    exact hz.2.le
  have hr : closure (rest U V (fun _ => t)) ⊆ {z | t ≤ infDist z U} :=
    closure_minimal (fun _ hz => hz.2.le) (isClosed_le continuous_const (continuous_infDist_pt U))
  exact disjoint_left.mpr fun _ hz hw => ht.not_ge (le_trans (hr hw) (hl hz))

end UniqueCFT.Entropy.Planar.PlanePartition
end
