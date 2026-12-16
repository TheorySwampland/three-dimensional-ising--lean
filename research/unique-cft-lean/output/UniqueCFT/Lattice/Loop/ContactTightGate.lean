module

public import UniqueCFT.Lattice.Loop.ContactReverse
public import UniqueCFT.Lattice.Loop.ContactTightBoundary

/-! Narrowing the two free arms leaves both small disks and all
transverse cuts unchanged. The newly exposed parts of the exterior
already belong to the original wings before narrowing. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Curve Reverse Narrow Metric

variable {m L ρ r : ℝ} {o i : Bool} {z : ℂ}

namespace Reverse.Size

def larger (g : Gate) (E : Set ℂ) : Gate := {g with seam := g.seam ∪ E}

private theorem separated {g : Gate} {A B : Set ℂ} (h : g.separated A B) (E : Set ℂ) :
    (larger g E).separated A B := by
  have hh {S T : Set ℂ} (ha : g.apart S T) : (larger g E).apart S T :=
    fun x hx hx' =>
      let k := ha x hx (fun hs => hx' (Or.inl hs))
      ⟨k.1,fun y hy hy' => k.2 y hy (fun hs => hy' (Or.inl hs))⟩
  exact h.imp hh hh

private theorem enlarged {g : Gate} (h : g.Cuts ∅) (E : Set ℂ) : (larger g E).Cuts ∅ :=
  ⟨h.disjoint,h.central,h.exterior,h.guards,h.cut_inside,h.keep_inside,
    fun i => separated (h.guard_free i) E,fun i => separated (h.cut_free i) E,
    fun i => separated (h.far_free i) E,separated h.prior_free E,h.central_free,
    fun i => (h.pieces i).trans (union_subset_union Subset.rfl subset_union_left),
    h.ends,fun i hi => separated (h.groups i hi) E⟩

variable (s : Size L ρ r)

def tightGate (m : ℝ) (o : Bool) := larger (s.line m o).gate (frontier (whole m L ρ o))

theorem tight_cuts (m : ℝ) (o : Bool) : (s.tightGate m o).Cuts ∅ :=
  enlarged (s.valid m o).cuts _

theorem tight_regions (m : ℝ) (o : Bool) : (s.tightGate m o).Regions :=
  let k := s.regions m o
  ⟨k.base,k.piece,k.hole,k.wing,k.keep,k.guard,k.cut⟩

theorem tight_seam (m : ℝ) (o : Bool) : CurveCover (s.tightGate m o).seam :=
  (rim_cover _ _ _ _ _).union (s.whole_cover _ _)

theorem tight_rest (hz : z ∈ (closure (tightWhole m L ρ o))ᶜ \ (s.tightGate m o).hole) :
    z ∈ ((s.tightGate m o).wing false ∪ (s.tightGate m o).wing true ∪
      (s.tightGate m o).joint) ∪ (s.tightGate m o).seam := by
  have h := (s.valid m o).opens
  by_cases hc : z ∈ closure (whole m L ρ o)
  · by_cases hu : z ∈ whole m L ρ o
    · rcases hu with (hu|hu)|hu
      · exact (h.inlet hu).imp (fun ha => Or.inl (Or.inl ha)) Or.inl
      · exact (hz.1 (subset_closure (Or.inl (Or.inr hu)))).elim
      exact (h.outlet hu).imp (fun ha => Or.inl (Or.inr ha)) Or.inl
    exact Or.inr (Or.inr ⟨hc,fun hn => hu (interior_subset hn)⟩)
  exact (h.remainder ⟨hc,hz.2⟩).imp id Or.inl

theorem tight_opens (m : ℝ) (o : Bool) :
    (s.tightGate m o).Opens ∅ (closure (tightWhole m L ρ o))ᶜ
      (tightPiece m L ρ o false) (tightPiece m L ρ o true) := by
  have h := (s.valid m o).opens
  have hm : outside m L ρ o ⊆ (closure (tightWhole m L ρ o))ᶜ :=
    compl_subset_compl.mpr (closure_mono (tightWhole_sub _ _ _ _))
  refine ⟨disjoint_bot_left,disjoint_left.mpr fun _ hz hw =>
    hw (subset_closure (Or.inl (Or.inl hz))),disjoint_left.mpr fun _ hz hw =>
    hw (subset_closure (Or.inr hz)),h.hole.trans hm,?_,
    fun _ hz => (h.inlet hz.1).imp id Or.inl,fun _ hz => (h.outlet hz.1).imp id Or.inl,
    fun _ hz => (h.middle hz).imp (fun hf => ⟨hm hf.1,hf.2⟩) Or.inl,
    fun _ hz => s.tight_rest hz⟩
  right
  intro z hz _
  have hc : z ∈ closure (tightWhole m L ρ o) :=
    by_contra fun hn => hz (Or.inr (Or.inr hn))
  have he := closure_mono (tightWhole_sub m L ρ o) hc
  have ht : z ∈ thickening (δ r) (closure (whole m L ρ o)) :=
    mem_thickening_iff.mpr ⟨z,he,(dist_self z).trans_lt s.positive⟩
  rw [thickening_closure] at ht
  exact ⟨s.in_bound (s.thick m o ht).1,fun _ hw _ => s.deep he hw⟩

end Reverse.Size

theorem tight_regular {allowed : ℝ → Prop} {admit : Gate → Set ℂ → Set ℂ → Set ℂ → Prop}
    (s : Size L ρ r) (ha : allowed r) (o : Bool)
    (had : admit (s.tightGate m o) (closure (tightWhole m L ρ o))ᶜ
      (tightPiece m L ρ o false) (tightPiece m L ρ o true)) :
    RegularBridge allowed admit (innerBase m L ρ o)
      (tightPiece m L ρ o false) (tightPiece m L ρ o true) := by
  refine .turn ((inner_disjoint _ _ _ _ _).mono_left (tight_sub _ _ _ _ _))
    ((inner_disjoint _ _ _ _ _).mono_left (tight_sub _ _ _ _ _))
    ((inner_gap _ _ _ _).mono (tight_sub _ _ _ _ _) (tight_sub _ _ _ _ _))
    (tightWhole_cover s.range s.pos s.small o) ?_
  exact .split (s.tightGate m o) (s.tight_cuts m o) (s.tight_opens m o) (s.tight_seam m o)
    (s.tight_regions m o) had fun k _ => regular (b := tag k) s.rad ha

end UniqueCFT.Entropy.Sweep.ArcLoop
end
