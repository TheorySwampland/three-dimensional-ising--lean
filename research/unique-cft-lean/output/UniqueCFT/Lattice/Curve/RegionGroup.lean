module

public import UniqueCFT.Lattice.Curve.RegionInner
public import UniqueCFT.Lattice.Curve.Collect

/-! A gate may ignore the seams of its geometric partition when
checking distances. The off-seam parts remain dense in each open
window, so separation extends to the full closures. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Narrow Set MeasureTheory Metric

variable {g : Gate} {P A B Γ : Set ℂ} {F : ℕ → Set ℂ} {n : ℕ}

theorem closure_without_seam (ha : IsOpen A) (hc : CurveCover Γ) :
    closure A ⊆ closure (A \ Γ) := by
  refine closure_minimal ?_ isClosed_closure
  intro z hz
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hp := (ha.inter isOpen_ball).measure_pos volume
    (show (A ∩ ball z ε).Nonempty from ⟨z,hz,mem_ball_self hε⟩)
  by_contra hn
  apply hp.ne'
  apply measure_mono_null _ hc.volume_zero
  intro x hx
  exact by_contra fun h => hn ⟨x,⟨hx.1,h⟩,by rw [dist_comm]; exact mem_ball.mp hx.2⟩

theorem Gate.separated.gap (h : g.separated A B) (hc : CurveCover g.seam)
    (ha : IsOpen A) (hb : IsOpen B) :
    ∀ x ∈ closure A, ∀ y ∈ closure B, g.δ ≤ dist x y := by
  intro x hx y hy
  have h₁ (z) (hz : z ∈ A \ g.seam) : closure (B \ g.seam) ⊆ {u | g.δ ≤ dist z u} := by
    refine closure_minimal ?_ (isClosed_le continuous_const (continuous_const.dist continuous_id'))
    intro w hw
    rcases h with h | h
    · exact (h z hz.1 hz.2).2 w hw.1 hw.2
    exact ((h w hw.1 hw.2).2 z hz.1 hz.2).trans_eq (dist_comm _ _)
  have h₂ : closure (A \ g.seam) ⊆ {z | g.δ ≤ dist z y} :=
    closure_minimal (fun z hz => h₁ z hz (closure_without_seam hb hc hy))
      (isClosed_le continuous_const (continuous_id'.dist continuous_const))
  exact h₂ (closure_without_seam ha hc hx)

theorem Gate.separated.closure (h : g.separated A B) (hc : CurveCover g.seam)
    (ha : IsOpen A) (hb : IsOpen B) : Disjoint (closure A) (closure B) := by
  refine disjoint_left.mpr fun x hx hy => g.positive.not_ge ?_
  simpa only [dist_self] using h.gap hc ha hb x hx x hy

theorem collect_open (ho : ∀ k < n, IsOpen (F k)) : IsOpen (collect F n) :=
  isOpen_iUnion fun k => isOpen_iUnion fun hk => ho k hk

theorem Gate.Cuts.group_gap (h : g.Cuts P) (hs : CurveCover g.seam)
    (hw : ∀ k < g.count, Windows (g.base k) (g.piece false k) (g.piece true k)) :
    ∀ k < g.count, Disjoint (closure (g.base k ∪ g.piece false k ∪ g.piece true k))
      (closure (collect g.base k ∪ collect (g.piece false) k ∪ collect (g.piece true) k)) := by
  intro k hk
  have h₀ := hw k hk
  have h₁ (j) (hj : j < k) := hw j (hj.trans hk)
  have hg := (h.groups k hk).closure hs ((h₀.left.union h₀.base).union h₀.right)
    (((collect_open fun j hj => (h₁ j hj).left).union
      (collect_open fun j hj => (h₁ j hj).base)).union
      (collect_open fun j hj => (h₁ j hj).right))
  rwa [Gate.group,Gate.before,union_comm (g.piece false k),
    union_comm (collect (g.piece false) k)] at hg

theorem Gate.Cuts.collected_windows (h : g.Cuts P) (hs : CurveCover g.seam)
    (hw : ∀ k < g.count, Windows (g.base k) (g.piece false k) (g.piece true k))
    (hn : n ≤ g.count) :
    Windows (collect g.base n) (collect (g.piece false) n) (collect (g.piece true) n) :=
  Windows.collect (fun k hk => hw k (hk.trans_le hn))
    (fun k hk => h.group_gap hs hw k (hk.trans_le hn))

end UniqueCFT.Entropy.Sweep.Curve
end
