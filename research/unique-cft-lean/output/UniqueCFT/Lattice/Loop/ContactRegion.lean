module

public import UniqueCFT.Lattice.Loop.ContactGate
public import UniqueCFT.Lattice.Curve.Region
import UniqueCFT.Lattice.Planar.SeamLimit

/-!
Transfer rectifiability through the line cut. It is enough to have
rectifiable level sets of the coordinate in the bounded part used by
the guard. No regularity of a distance level of the transverse cut
is needed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.LineCut

open Metric Set Narrow Bornology

variable {A B : Set ℂ} {p : LineCut}

private theorem join_cover (ha : CurveCover (frontier A)) (hb : CurveCover (frontier B)) :
    CurveCover (frontier (A ∪ B)) :=
  (ha.union hb).mono ((frontier_union_subset _ _).trans
    (union_subset_union inter_subset_left inter_subset_right))

private theorem collect_cover {n : ℕ} {F : ℕ → Set ℂ}
    (hf : ∀ k < n, CurveCover (frontier (F k))) :
    CurveCover (frontier (collect F n)) := by
  apply (Gate.curve_collect hf).mono
  simpa only [collect,Finset.mem_range,Finset.mem_coe] using
    (Finset.range n).finite_toSet.frontier_biUnion_subset F

theorem continuous_coord (p : LineCut) (i : Bool) : Continuous (p.coord i) := by
  apply Metric.continuous_iff.mpr
  intro z ε hε
  refine ⟨ε,hε,fun w hw => ?_⟩
  rw [Real.dist_eq,coord,coord,orient_dist]
  exact (p.lip _ _).trans_lt hw

private theorem level_cover (hx : ∀ c, CurveCover {z | p.x z = c ∧ ‖z‖ ≤ p.R})
    (i : Bool) (c : ℝ) : CurveCover {z | p.coord i z = c ∧ ‖z‖ ≤ p.R} := by
  cases i
  · exact hx c
  apply (hx (-c)).mono
  exact fun _ hz => ⟨neg_eq_iff_eq_neg.mp hz.1,hz.2⟩

private theorem intersect_cover (ha : CurveCover (frontier A)) (hb : A ⊆ p.support)
    (h : p.Valid) (hx : ∀ c, CurveCover {z | p.x z = c ∧ ‖z‖ ≤ p.R})
    {i : Bool} {c : ℝ} (hd : ∀ z ∈ frontier B, p.coord i z = c) :
    CurveCover (frontier (A ∩ B)) := by
  have ht : closure A ⊆ {z | ‖z‖ ≤ p.R} :=
    closure_minimal (fun _ hz => h.support_le (hb hz)) (isClosed_le continuous_norm continuous_const)
  apply (ha.union (level_cover hx i c)).mono
  intro z hz
  rcases frontier_inter_subset _ _ hz with hu|hv
  · exact Or.inl hu.1
  exact Or.inr ⟨hd z hv.2,ht hv.1⟩

theorem Valid.regions (h : p.Valid)
    (hu : CurveCover (frontier p.U)) (hv : CurveCover (frontier p.V))
    (hb : CurveCover (frontier (p.B \ p.hole))) (hh : CurveCover (frontier p.hole))
    (hx : ∀ c, CurveCover {z | p.x z = c ∧ ‖z‖ ≤ p.R})
    (hbase : ∀ k < p.count, CurveCover (frontier (p.base k)) ∧ IsBounded (p.base k))
    (hpiece : ∀ i, ∀ k < p.count, CurveCover (frontier (p.piece i k)) ∧
      IsBounded (p.piece i k)) : p.gate.Regions := by
  have hs : CurveCover (frontier p.support) := join_cover (join_cover hu hv) hb
  have hj : CurveCover (frontier p.joint) := collect_cover fun k hk => (hbase k hk).1
  have ht := hs.frontier_diff hj
  have hw (i : Bool) : CurveCover (frontier (p.wing i)) := by
    have he : p.wing i = (p.support \ p.joint) ∩ {z | 0 < p.coord i z} := by
      ext z
      exact and_assoc.symm
    rw [he]
    exact intersect_cover ht sdiff_subset h hx (i := i) (c := 0)
      (fun _ hz => (frontier_lt_subset_eq continuous_const (p.continuous_coord i) hz).symm)
  have h₁ : IsBounded p.support :=
    isBounded_iff_forall_norm_le.mpr ⟨p.R,fun _ hz => h.support_le hz⟩
  have h₂ (i) : p.keep i ⊆ p.support := fun _ hz => hz.1.1
  have hk (i) : CurveCover (frontier (p.keep i)) :=
    intersect_cover (hw i) (fun _ hz => hz.1) h hx (B := {z | p.coord i z ≤ 3*p.ρ/2})
      (i := i) (c := 3*p.ρ/2)
      (fun _ hz => frontier_le_subset_eq (p.continuous_coord i) continuous_const hz)
  have hg : CurveCover (frontier p.unionWing) := join_cover (join_cover (hw _) (hw _)) hj
  refine ⟨hbase,hpiece,hh,hw,fun i => ⟨hk i,h₁.subset (h₂ i)⟩,
    fun i => ⟨(p.cover i).cover.frontier_diff hg,(p.cover i).bounded.subset sdiff_subset⟩,
    fun i => ⟨?_,h₁.subset (fun _ hz => h₂ i hz.1)⟩⟩
  exact intersect_cover (hk i) (h₂ i) h hx (B := {z | 5*p.ρ/4 ≤ p.coord i z})
    (i := i) (c := 5*p.ρ/4)
    (fun _ hz => (frontier_le_subset_eq continuous_const (p.continuous_coord i) hz).symm)

end UniqueCFT.Entropy.Sweep.Curve.LineCut
end
