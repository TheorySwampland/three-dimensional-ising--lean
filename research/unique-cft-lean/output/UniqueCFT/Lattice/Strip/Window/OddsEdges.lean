module

public import UniqueCFT.Lattice.Strip.Window.OddsRegion
public import UniqueCFT.Lattice.Transfer.Extension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The maximum-norm level sets used in radial cuts are compact curves.
The half-open cells of the partition have their frontiers on the same
curves as the closed cells. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Likelihood

open Entropy Narrow Set Filter Metric Bornology

def squareLevel (c : ℂ) (r : ℝ) : Set ℂ :=
  {z | dist (Germ.lift z) (Germ.lift c) = r}

theorem continuous_squareDist (c : ℂ) :
    Continuous (fun z => dist (Germ.lift z) (Germ.lift c)) := by
  have h : Continuous Germ.lift := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact Complex.continuous_re
    · exact Complex.continuous_im
  exact h.dist continuous_const

theorem compact_squareLevel (c : ℂ) (r : ℝ) : IsCompact (squareLevel c r) := by
  apply (isCompact_closedBall c (2*r)).of_isClosed_subset
    (isClosed_eq (continuous_squareDist c) continuous_const)
  intro z hz
  exact mem_closedBall.mpr ((Germ.dist_of_lift z c).trans_eq (congrArg (2 * ·) hz))

theorem cover_squareLevel (c : ℂ) {r : ℝ} (hr : 0 < r) :
    CurveCover (squareLevel c r) := by
  apply (Germ.edges_cover c (show 0 < 2 * r by linarith)).mono
  intro z hz
  change dist (Germ.lift z) (Germ.lift c) = r at hz
  obtain ⟨h₁, h₂⟩ := (Germ.dist_lift_le hr.le).mp hz.le
  rw [abs_le] at h₁ h₂
  have hi : z.im ∈ Icc (c.im - r) (c.im + r) := ⟨by linarith, by linarith⟩
  have hj : z.re ∈ Icc (c.re - r) (c.re + r) := ⟨by linarith, by linarith⟩
  obtain ⟨i, he⟩ := ((dist_pi_eq_iff hr).mp hz).1
  unfold Germ.edges
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  fin_cases i
  · have he' : dist (0 : ℝ) 0 = r := he
    rw [dist_self] at he'
    exact (hr.ne he').elim
  · change dist z.re c.re = r at he
    rw [Real.dist_eq, abs_eq hr.le] at he
    rcases he with he | he
    · refine Or.inl (Or.inl (Or.inr ⟨_, hi, ?_⟩))
      exact Complex.ext (by change c.re + r = z.re; linarith) rfl
    · refine Or.inl (Or.inl (Or.inl ⟨_, hi, ?_⟩))
      exact Complex.ext (by change c.re - r = z.re; linarith) rfl
  · change dist z.im c.im = r at he
    rw [Real.dist_eq, abs_eq hr.le] at he
    rcases he with he | he
    · refine Or.inr ⟨_, hj, ?_⟩
      exact Complex.ext rfl (by change c.im + r = z.im; linarith)
    · refine Or.inl (Or.inr ⟨_, hj, ?_⟩)
      exact Complex.ext rfl (by change c.im - r = z.im; linarith)

theorem frontier_squareIndex {l : ℝ} (hl : 0 < l) (i : PlaneSite) :
    frontier {z | Germ.index l z = i} ⊆ squareLevel (Germ.center l i) (l / 2) := by
  let f z := dist (Germ.lift z) (Germ.lift (Germ.center l i))
  have hc : Continuous f := continuous_squareDist _
  have h₁ : {z | Germ.index l z = i} ⊆ {z | f z ≤ l / 2} := by
    intro z hz
    change Germ.index l z = i at hz
    change dist (Germ.lift z) (Germ.lift (Germ.center l i)) ≤ _
    rw [← hz]
    exact Germ.dist_index hl _
  have h₂ : {z | f z < l / 2} ⊆ {z | Germ.index l z = i} := by
    intro z hz
    by_contra he
    have hd := Germ.centers_separated hl (show Germ.index l z ≠ i from he)
    have ht := dist_triangle (Germ.lift (Germ.center l (Germ.index l z)))
      (Germ.lift z) (Germ.lift (Germ.center l i))
    rw [dist_comm _ (Germ.lift z)] at ht
    have hu : dist (Germ.lift z) (Germ.lift (Germ.center l i)) < l / 2 := hz
    linarith only [hd, ht, hu, Germ.dist_index hl z]
  intro z hz
  exact le_antisymm (closure_minimal h₁ (isClosed_le hc continuous_const) hz.1)
    (le_of_not_gt fun h => hz.2 (interior_maximal h₂ (isOpen_lt hc continuous_const) h))

end UniqueCFT.StripWindow.Likelihood
end
