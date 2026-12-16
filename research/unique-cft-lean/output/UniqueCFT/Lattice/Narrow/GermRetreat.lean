module

public import UniqueCFT.Lattice.Narrow.GermGrid
import Mathlib.Tactic.Linarith

/-! Trimming each planar square by a fixed margin leaves only a tube
around finitely many line segments. The line segments do not depend on
the margin or on the microscopic lattice spacing. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow.Germ

open Set Metric Bornology

variable {l η : ℝ} {U : Set ℂ} {z c : ℂ} {i : PlaneSite}

/-- The retained sites form the intersection of U with a closed inset square. -/
def core (U : Set ℂ) (l η : ℝ) (i : PlaneSite) : Set ℂ :=
  {z ∈ U | dist (lift z) (lift (center l i)) ≤ l / 2 - η}

/-- The four sides of a square in the complex plane. -/
def edges (c : ℂ) (l : ℝ) : Set ℂ :=
  ((fun u : ℝ => (⟨c.re - l / 2, u⟩ : ℂ)) '' Icc (c.im - l / 2) (c.im + l / 2)) ∪
  ((fun u : ℝ => (⟨c.re + l / 2, u⟩ : ℂ)) '' Icc (c.im - l / 2) (c.im + l / 2)) ∪
  ((fun u : ℝ => (⟨u, c.im - l / 2⟩ : ℂ)) '' Icc (c.re - l / 2) (c.re + l / 2)) ∪
  ((fun u : ℝ => (⟨u, c.im + l / 2⟩ : ℂ)) '' Icc (c.re - l / 2) (c.re + l / 2))

/-- All edges used for the deletion estimate. -/
def seams (hU : IsBounded U) (hl : 0 < l) :=
  ⋃ i ∈ cells hU hl, edges (center l i) l

private theorem vertical (x : ℝ) :
    ContDiff ℝ 1 (fun u : ℝ => (⟨x, u⟩ : ℂ)) := by
  have he : (fun u : ℝ => (⟨x, u⟩ : ℂ)) = fun u : ℝ => (x : ℂ) + u * Complex.I := by
    funext u; apply Complex.ext <;> simp
  rw [he]
  exact contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)

private theorem horizontal (y : ℝ) :
    ContDiff ℝ 1 (fun u : ℝ => (⟨u, y⟩ : ℂ)) := by
  have he : (fun u : ℝ => (⟨u, y⟩ : ℂ)) = fun u : ℝ => (u : ℂ) + y * Complex.I := by
    funext u; apply Complex.ext <;> simp
  rw [he]
  exact Complex.ofRealCLM.contDiff.add contDiff_const

theorem edges_cover (c : ℂ) (hl : 0 < l) : CurveCover (edges c l) := by
  unfold edges
  refine ((CurveCover.union ?_ ?_).union ?_).union ?_
  · exact CurveCover.smooth (by linarith) (vertical _).contDiffOn
  · exact CurveCover.smooth (by linarith) (vertical _).contDiffOn
  · exact CurveCover.smooth (by linarith) (horizontal _).contDiffOn
  · exact CurveCover.smooth (by linarith) (horizontal _).contDiffOn

theorem seams_cover (hU : IsBounded U) (hl : 0 < l) : CurveCover (seams hU hl) :=
  CurveCover.biUnion _ (fun _ _ => edges_cover _ hl)

private theorem dist_vertical (z : ℂ) (x : ℝ) :
    dist z ⟨x, z.im⟩ = |z.re - x| := by
  have he : z - (⟨x, z.im⟩ : ℂ) = ((z.re - x : ℝ) : ℂ) := by apply Complex.ext <;> simp
  rw [dist_eq_norm, he, Complex.norm_real, Real.norm_eq_abs]

private theorem dist_horizontal (z : ℂ) (y : ℝ) :
    dist z ⟨z.re, y⟩ = |z.im - y| := by
  have he : z - (⟨z.re, y⟩ : ℂ) = ((z.im - y : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp
  rw [dist_eq_norm, he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- The open tube of width η already covers the entire lost region.
Points at distance exactly η from the edge remain in the core. -/
theorem retreat_edge (hη : η < l / 2) (hc : dist (lift z) (lift c) ≤ l / 2)
    (h : l / 2 - η < dist (lift z) (lift c)) : z ∈ thickening η (edges c l) := by
  have hp := dist_nonneg.trans hc
  obtain ⟨hx, hy⟩ := (dist_lift_le hp).mp hc
  rw [abs_le] at hx hy
  have hs := (dist_lift_le (sub_nonneg.mpr hη.le) (z := z) (w := c)).not.mp h.not_ge
  simp only [abs_le] at hs
  have hi : z.im ∈ Icc (c.im - l / 2) (c.im + l / 2) := ⟨by linarith, by linarith⟩
  have hr : z.re ∈ Icc (c.re - l / 2) (c.re + l / 2) := ⟨by linarith, by linarith⟩
  apply mem_thickening_iff.mpr
  rcases not_and_or.mp hs with h₁ | h₂
  · rcases not_and_or.mp h₁ with ha | ha
    · refine ⟨⟨c.re - l / 2, z.im⟩, Or.inl (Or.inl (Or.inl ⟨_, hi, rfl⟩)), ?_⟩
      rw [dist_vertical, abs_of_nonneg (by linarith)]
      linarith
    · refine ⟨⟨c.re + l / 2, z.im⟩, Or.inl (Or.inl (Or.inr ⟨_, hi, rfl⟩)), ?_⟩
      rw [dist_vertical, abs_of_nonpos (by linarith)]
      linarith
  · rcases not_and_or.mp h₂ with ha | ha
    · refine ⟨⟨z.re, c.im - l / 2⟩, Or.inl (Or.inr ⟨_, hr, rfl⟩), ?_⟩
      rw [dist_horizontal, abs_of_nonneg (by linarith)]
      linarith
    · refine ⟨⟨z.re, c.im + l / 2⟩, Or.inr ⟨_, hr, rfl⟩, ?_⟩
      rw [dist_horizontal, abs_of_nonpos (by linarith)]
      linarith

theorem retreat (hU : IsBounded U) (hl : 0 < l) (hη : η < l / 2) :
    U \ (⋃ i ∈ cells hU hl, core U l η i) ⊆ thickening η (seams hU hl) := by
  rintro x ⟨hx, hn⟩
  have hi := (mem_cells hU hl).mpr (show ∃ z ∈ U, index l z = index l x from ⟨x, hx, rfl⟩)
  have hd := lt_of_not_ge (fun he => hn (mem_iUnion₂.mpr ⟨_, hi, hx, he⟩))
  exact thickening_subset_of_subset η (fun _ h => mem_iUnion₂.mpr ⟨_, hi, h⟩)
    (retreat_edge hη (dist_index hl x) hd)

end UniqueCFT.Narrow.Germ
end
