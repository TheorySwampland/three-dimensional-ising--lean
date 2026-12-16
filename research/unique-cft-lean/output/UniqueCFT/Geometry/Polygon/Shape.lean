module

public import UniqueCFT.Geometry.ArcChart
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! The centrally symmetric regular polygon as a sum of n equal
segments. Its top side runs from -l to zero, so the center of its
upper-right circular arc is the origin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Polygon

open Set Real Metric
open scoped Topology

/-- Exterior turn of a regular polygon with twice n sides. -/
def turn (n : ℕ) := π / n

/-- Directions of the n generating segments, from left to right or
upwards. -/
def edgeVector (n : ℕ) (j : Fin n) : ℂ :=
  asComplex (tangent (normal (-((j:ℝ) * turn n))))

theorem edgeVector_re (n : ℕ) (j : Fin n) :
    (edgeVector n j).re = cos ((j:ℝ) * turn n) := by
  simp [edgeVector, asComplex, tangent, normal]

theorem edgeVector_im (n : ℕ) (j : Fin n) :
    (edgeVector n j).im = sin ((j:ℝ) * turn n) := by
  simp [edgeVector, asComplex, tangent, normal]

/-- All coefficients between -l and zero give the closed polygon. -/
def centerMap (n : ℕ) : (Fin n → ℝ) →L[ℝ] ℂ :=
  ∑ j : Fin n, (ContinuousLinearMap.proj j).smulRight (edgeVector n j)

theorem centerMap_apply (n : ℕ) (t : Fin n → ℝ) :
    centerMap n t = ∑ j : Fin n, t j • edgeVector n j := by
  simp only [centerMap, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply]

def core (n : ℕ) (l : ℝ) : Set ℂ := centerMap n '' Icc (fun _ => -l) 0

/-- Open circular rounding, of radius r, of the polygon with side l. -/
def rounded (n : ℕ) (l r : ℝ) : Set ℂ := ⋃ z ∈ core n l, ball z r

variable {n : ℕ} {l r x : ℝ} {z : ℂ}

theorem compact_core (n : ℕ) (l : ℝ) : IsCompact (core n l) :=
  isCompact_Icc.image (centerMap n).continuous

theorem convex_core (n : ℕ) (l : ℝ) : Convex ℝ (core n l) :=
  (convex_Icc _ _).linear_image (centerMap n).toLinearMap

theorem open_rounded (n : ℕ) (l r : ℝ) : IsOpen (rounded n l r) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

theorem mem_rounded : z ∈ rounded n l r ↔ ∃ c ∈ core n l, dist z c < r := by
  simp only [rounded, mem_iUnion, exists_prop, mem_ball]

theorem top_segment (hn : 0 < n) (hx : x ∈ Icc (-l) 0) :
    (x:ℂ) ∈ core n l := by
  let k : Fin n := ⟨0, hn⟩
  let t := fun j : Fin n => if j = k then x else 0
  refine ⟨t, ⟨?_,?_⟩, ?_⟩
  · intro j
    unfold t
    split
    · exact hx.1
    · exact hx.1.trans hx.2
  · intro j
    unfold t
    split
    · exact hx.2
    · exact le_rfl
  rw [centerMap_apply, Finset.sum_eq_single k]
  · have he : edgeVector n k = 1 := by
      apply Complex.ext <;> simp [edgeVector_re, edgeVector_im, k]
    simp [t, he]
  · intro j _ hj
    simp [t, hj]
  · simp

theorem core_zero (hn : 0 < n) (hl : 0 ≤ l) : (0 : ℂ) ∈ core n l := by
  simpa using top_segment hn (l := l) (x := 0) ⟨neg_nonpos.mpr hl, le_rfl⟩

theorem ball_subset (hn : 0 < n) (hl : 0 ≤ l) (r : ℝ) :
    ball (0 : ℂ) r ⊆ rounded n l r :=
  fun _ hz => mem_rounded.mpr ⟨0, core_zero hn hl, hz⟩

end UniqueCFT.Geometry.Polygon
end
