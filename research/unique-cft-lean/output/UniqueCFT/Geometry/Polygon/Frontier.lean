module

public import UniqueCFT.Geometry.Polygon.Width
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Every boundary point is either on a circle centered at the image
of a vertex of the generating box, or on a line perpendicular to one
of the two normals of a generating segment. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Polygon

open Set Real Metric
open scoped Topology
open scoped RealInnerProductSpace ComplexConjugate

variable {n : ℕ} {l r : ℝ} {z d : ℂ}

theorem nearest (hn : 0 < n) (hl : 0 ≤ l) (hz : z ∈ frontier (rounded n l r)) :
    ∃ c ∈ core n l, ‖z-c‖ = r ∧ ∀ w ∈ core n l, ⟪z-c, w-c⟫ ≤ 0 := by
  obtain ⟨c,hc,he⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨0,core_zero hn hl⟩ (compact_core n l).isComplete (convex_core n l) z
  refine ⟨c,hc,?_,(norm_eq_iInf_iff_real_inner_le_zero (convex_core n l) hc).mp he⟩
  rw [frontier, (open_rounded _ _ _).interior_eq] at hz
  have hlo : r ≤ ‖z-c‖ := le_of_not_gt fun h =>
    hz.2 (mem_rounded.mpr ⟨c,hc,by rwa [dist_eq_norm]⟩)
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) hlo
  obtain ⟨y,hy,hy'⟩ := Metric.mem_closure_iff.mp hz.1 ε hε
  obtain ⟨b,hb,hb'⟩ := mem_rounded.mp hy
  have hmin := ciInf_le (show BddBelow (range fun w : core n l => ‖z - (w:ℂ)‖)
    from ⟨0,by rintro _ ⟨w,rfl⟩; exact norm_nonneg _⟩) (⟨b,hb⟩ : core n l)
  rw [he]
  exact hmin.trans (by
    change ‖z-b‖ ≤ r + ε
    rw [← dist_eq_norm, add_comm]
    exact (dist_triangle z y b).trans (add_le_add hy'.le hb'.le))

/-- The finitely many possible centers of circular arcs. -/
def corners (n : ℕ) (l : ℝ) : Set ℂ :=
  Set.range (fun b : Fin n → Bool => centerMap n (fun j => if b j then -l else 0))

theorem finite_corners (n : ℕ) (l : ℝ) : (corners n l).Finite := finite_range _

theorem corners_subset (n : ℕ) (hl : 0 ≤ l) : corners n l ⊆ core n l := by
  rintro _ ⟨b,rfl⟩
  refine ⟨_,⟨?_,?_⟩,rfl⟩
  · intro j
    dsimp only [Pi.zero_apply]
    split <;> first | exact le_rfl | exact neg_nonpos.mpr hl
  · intro j
    dsimp only [Pi.zero_apply]
    split <;> first | exact le_rfl | exact neg_nonpos.mpr hl

theorem corner_or_orthogonal (hc : z ∈ core n l)
    (hmax : ∀ w ∈ core n l, ⟪d, w-z⟫ ≤ 0) :
    z ∈ corners n l ∨ ∃ j : Fin n, ⟪d, edgeVector n j⟫ = 0 := by
  classical
  obtain ⟨x,hx,rfl⟩ := hc
  by_cases ht : ∀ j : Fin n, x j = -l ∨ x j = 0
  · left
    refine ⟨fun j => decide (x j = -l), congrArg (centerMap n) ?_⟩
    funext j
    by_cases h : x j = -l
    · simp [h]
    · simpa only [decide_eq_true_eq, ite_eq_right h] using ((ht j).resolve_left h).symm
  right
  push Not at ht
  obtain ⟨j,hj,hj'⟩ := ht
  have ht₁ : -l < x j := lt_of_le_of_ne (hx.1 j) hj.symm
  have ht₂ : x j < 0 := lt_of_le_of_ne (hx.2 j) hj'
  have hu (y : ℝ) (hy : y ∈ Icc (-l) 0) :
      (y - x j) * ⟪d, edgeVector n j⟫ ≤ 0 := by
    let u := Function.update x j y
    have ht : u ∈ Icc (fun _ => -l) 0 := by
      rw [Set.mem_Icc]
      constructor
      · intro i
        by_cases h : i = j
        · subst i; simpa [u] using hy.1
        · simpa [u,h] using (show -l ≤ x i from hx.1 i)
      · intro i
        by_cases h : i = j
        · subst i; simpa [u] using hy.2
        · simpa [u,h] using (show x i ≤ 0 from hx.2 i)
    have he : centerMap n (u-x) = (y-x j) • edgeVector n j := by
      rw [centerMap_apply, Finset.sum_eq_single j]
      · simp [u]
      · intro k _ hk
        simp [u, hk]
      · simp
    have h := hmax _ ⟨u,ht,rfl⟩
    rw [← map_sub, he, real_inner_smul_right] at h
    exact h
  have hl := ht₁.le.trans ht₂.le
  exact ⟨j, le_antisymm
    (nonpos_of_mul_nonpos_right (hu 0 ⟨hl,le_rfl⟩) (sub_pos.mpr ht₂))
    (nonneg_of_mul_nonpos_right (hu (-l) ⟨le_rfl,hl⟩) (sub_neg.mpr ht₁))⟩

end UniqueCFT.Geometry.Polygon
end
