module

public import UniqueCFT.Lattice.Loop.Splice.Inward.Valid
public import UniqueCFT.Lattice.Loop.Splice.Inward.TightBuffer
import Mathlib.Tactic.Linarith

/-! Trimming the auxiliary boxes preserves the whole cut and every
admissible movement of its thresholds. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Anchor Metric Set Curve

variable (p : Track) {z : ℂ} {i : Bool}

theorem tight_ends (i : Bool) : p.tightPlan.ends i = p.tight i ∪ p.finger i := by
  ext z
  change z ∈ collect (p.tightPiece i) 2 ↔ _
  simp only [collect,mem_iUnion,mem_union]
  constructor
  · rintro ⟨k,hk,hz⟩
    exact (show k = 0 ∨ k = 1 by omega).elim
      (fun he => Or.inl (by subst k; exact hz)) (fun he => Or.inr (by subst k; exact hz))
  rintro (hz|hz)
  · exact ⟨0,by decide,hz⟩
  exact ⟨1,by decide,hz⟩

theorem tight_prior (i : Bool) (k : ℕ) :
    collect (p.tightPiece i) k ⊆ collect (p.piece i) k :=
  iUnion₂_mono fun _ _ => p.tightPiece_sub _ _

theorem tight_groups (k : ℕ) (hk : k < p.tightPlan.count) :
    p.tightPlan.gate.separated (p.tightPlan.gate.group k) (p.tightPlan.gate.before k) := by
  have ha : p.tightPlan.gate.group k ⊆ p.plan.gate.group k :=
    union_subset_union (union_subset_union (p.tightPiece_sub false k) Subset.rfl)
      (p.tightPiece_sub true k)
  have hb : p.tightPlan.gate.before k ⊆ p.plan.gate.before k :=
    union_subset_union (union_subset_union (p.tight_prior false k) Subset.rfl)
      (p.tight_prior true k)
  rcases p.groups k hk with h|h
  · exact .inl fun z hz he =>
      ⟨(h z (ha hz) he).1,fun w hw => (h z (ha hz) he).2 w (hb hw)⟩
  exact .inr fun z hz he =>
    ⟨(h z (hb hz) he).1,fun w hw => (h z (hb hz) he).2 w (ha hw)⟩

theorem tight_kept (hz : z ∈ p.plan.wing i) (hu : p.plan.coord i z ≤ 7*p.ρ/4) :
    z ∈ p.tightPlan.ends i ∪ p.tightPlan.seam := by
  rw [p.tight_ends]
  have he : |p.axisCut z| = p.plan.coord i z :=
    (abs_orient i _).symm.trans (abs_of_pos hz.2.2)
  rcases p.strip hz.1 hz.2.1 (he.trans_le (by linarith only [hu,p.size])) with hh|hh
  · exact Or.inl (Or.inl (p.retained_tight hz hu hh))
  have hk : orient i (p.across z) = p.plan.coord i z := by rw [← hh.1]; rfl
  exact (p.rect (hk.symm ▸ hz.2.2) (hk.trans_lt (by linarith only [hu,p.size])) hh.2.1 hz.2.1).imp_left Or.inr

theorem tight_buffer {w : ℂ} (hw : w ∈ p.plan.wing i)
    (hl : 5*p.ρ/4 ≤ p.plan.coord i w) (hu : p.plan.coord i w ≤ 7*p.ρ/4)
    (hd : dist z w < 2*p.δ) : z ∈ p.tightPlan.ends i ∪ p.tightPlan.seam := by
  rw [p.tight_ends]
  have he : |p.axisCut w| = p.plan.coord i w :=
    (abs_orient i _).symm.trans (abs_of_pos hw.2.2)
  rcases p.strip hw.1 hw.2.1 (he.trans_le (by linarith only [hu,p.size])) with hh|hh
  · exact .inl (.inl (p.buffer_tight hw hl hu hd hh))
  exact (p.buffer_finger hw hl hu hd hh).imp_left Or.inr

theorem tight_valid : p.tightPlan.Valid := by
  have h := p.valid
  refine ⟨h.bound,h.inlet,h.outlet,h.left,h.right,h.hole,h.deep,h.middle,
    h.narrow,h.axis,?_,?_,h.ends.mono (p.tight_prior false 2) (p.tight_prior true 2),p.tight_groups⟩
  · intro i z hz
    exact p.tight_kept hz.1 ((show p.plan.coord i z ≤ 3*p.ρ/2 from hz.2).trans
      (by linarith only [p.size]))
  intro i z hz
  obtain ⟨w,hw,hd⟩ := mem_thickening_iff.mp hz
  exact p.tight_buffer hw.1.1 hw.2 ((show p.plan.coord i w ≤ 3*p.ρ/2 from hw.1.2).trans
    (by linarith only [p.size])) hd

theorem tight_flex_valid {a b : ℝ} (H : p.tightPlan.Bend a b) : (p.tightPlan.flex H).Valid := by
  apply p.tight_valid.flex
  · intro i
    rw [LineCut.flex_keep]
    exact fun _ hz => p.tight_kept hz.1 (hz.2.trans H.high)
  intro i
  rw [LineCut.flex_cut]
  intro z hz
  obtain ⟨w,hw,hd⟩ := mem_thickening_iff.mp hz
  exact p.tight_buffer hw.1 (H.low.trans hw.2.1) (hw.2.2.trans H.high) hd

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
