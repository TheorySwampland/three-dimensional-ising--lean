module

public import UniqueCFT.Geometry.Polygon.Extend
public import UniqueCFT.Geometry.Polygon.Width
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith

/-! Intermediate convex polygons with different lengths for different
pairs of opposite edges. Updating a single length amounts to one
ordinary horizontal extension after a rigid motion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Polygon

open Set Real Metric
open scoped Topology

open scoped Pointwise

/-- Variable-length version of the regular polygon core. -/
def frame {n : ℕ} (L : Fin n → ℝ) := centerMap n '' Icc (-L) 0

/-- Rounding of the variable-length polygon. -/
def body {n : ℕ} (L : Fin n → ℝ) (r : ℝ) := ⋃ z ∈ frame L, ball z r

variable {n : ℕ} {L M : Fin n → ℝ} {r l h : ℝ} {z : ℂ}

theorem body_const (n : ℕ) (l r : ℝ) :
    body (fun _ : Fin n => l) r = rounded n l r := rfl

theorem mem_body : z ∈ body L r ↔ ∃ c ∈ frame L, dist z c < r := by
  simp only [body, mem_iUnion, exists_prop, mem_ball]

theorem compact_frame (L : Fin n → ℝ) : IsCompact (frame L) :=
  isCompact_Icc.image (centerMap n).continuous

theorem open_body (L : Fin n → ℝ) (r : ℝ) : IsOpen (body L r) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

theorem convex_body (L : Fin n → ℝ) (r : ℝ) : Convex ℝ (body L r) := by
  have he : body L r = frame L + ball (0:ℂ) r := by
    ext z
    rw [mem_body, Set.mem_add]
    constructor
    · rintro ⟨c,hc,hz⟩
      refine ⟨c,hc,z-c,?_,add_sub_cancel _ _⟩
      rwa [mem_ball, dist_zero_right, ← dist_eq_norm]
    · rintro ⟨c,hc,w,hw,rfl⟩
      exact ⟨c,hc,by simpa using hw⟩
  rw [he]
  exact ((convex_Icc _ _).linear_image (centerMap n).toLinearMap).add (convex_ball _ _)

theorem body_mono (h : L ≤ M) (r : ℝ) : body L r ⊆ body M r := by
  intro z hz
  obtain ⟨c,⟨x,hx,rfl⟩,hd⟩ := mem_body.mp hz
  exact mem_body.mpr ⟨_,⟨x,⟨(neg_le_neg h).trans hx.1,hx.2⟩,rfl⟩,hd⟩

/-- Starting from a regular polygon of side l, increase the final k
generating lengths by h. -/
def sideTable (n k : ℕ) (l h : ℝ) (j : Fin n) := if k + j.val < n then l else l+h

def partialBody (n k : ℕ) (l h r : ℝ) := body (sideTable n k l h) r

theorem partial_zero (n : ℕ) (l h r : ℝ) : partialBody n 0 l h r = rounded n l r := by
  have he : sideTable n 0 l h = fun _ => l := funext fun i => by simp [sideTable, i.isLt]
  rw [partialBody, he, body_const]

theorem partial_last (n : ℕ) (l h r : ℝ) : partialBody n n l h r = rounded n (l+h) r := by
  have he : sideTable n n l h = fun _ => l+h := funext fun i => by simp [sideTable]
  rw [partialBody, he, body_const]

theorem partial_bounds (n k : ℕ) (l r : ℝ) (hh : 0 ≤ h) :
    rounded n l r ⊆ partialBody n k l h r ∧
    partialBody n k l h r ⊆ rounded n (l+h) r := by
  rw [← body_const, ← body_const, partialBody]
  constructor
  · refine body_mono (fun i => ?_) r
    unfold sideTable
    split <;> first | exact le_rfl | exact le_add_of_nonneg_right hh
  · refine body_mono (fun i => ?_) r
    unfold sideTable
    split <;> first | exact le_rfl | exact le_add_of_nonneg_right hh

end UniqueCFT.Geometry.Polygon
end
