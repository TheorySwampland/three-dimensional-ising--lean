module

public import UniqueCFT.Geometry.Polygon.Table
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Separate the first and last segments of a variable-length polygon.
These explicit coordinate formulas avoid choosing boundary points or
decompositions of individual exposed faces. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Polygon

open Set Real Metric
open scoped Topology
variable {m : ℕ} {L : Fin m → ℝ} {w : ℂ} {l r h : ℝ}

def prepend (l : ℝ) (L : Fin m → ℝ) : Fin (m+1) → ℝ := Fin.cons l L
def append (L : Fin m → ℝ) (l : ℝ) : Fin (m+1) → ℝ := Fin.snoc L l

theorem edge_zero (m : ℕ) : edgeVector (m+1) 0 = 1 := by
  apply Complex.ext <;> simp [edgeVector_re,edgeVector_im]

theorem mem_prepend :
    w ∈ body (prepend l L) r ↔ ∃ a ∈ Icc (-l) 0, ∃ t ∈ Icc (-L) 0,
      dist w ((a:ℂ) + ∑ i : Fin m, t i • edgeVector (m+1) i.succ) < r := by
  rw [mem_body]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,hz⟩
    have hu (j : Fin (m+1)) : -prepend l L j ≤ x j ∧ x j ≤ 0 := ⟨hx.1 j,hx.2 j⟩
    have hh (i : Fin m) : -L i ≤ x i.succ ∧ x i.succ ≤ 0 := by
      simpa [prepend] using hu i.succ
    refine ⟨x 0, by simpa [prepend] using hu 0,fun i => x i.succ,
      ⟨fun i => (hh i).1,fun i => (hh i).2⟩, ?_⟩
    simpa only [centerMap_apply, Fin.sum_univ_succ, edge_zero, Complex.real_smul, mul_one] using hz
  · rintro ⟨a,ha,t,ht,hz⟩
    have hu (j : Fin (m+1)) : -prepend l L j ≤ prepend a t j ∧ prepend a t j ≤ 0 := by
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa [prepend] using ha
      · simpa [prepend] using (show -L i ≤ t i ∧ t i ≤ 0 from ⟨ht.1 i,ht.2 i⟩)
    refine ⟨_,⟨prepend a t,⟨fun j => (hu j).1,fun j => (hu j).2⟩,rfl⟩,?_⟩
    simpa only [centerMap_apply, Fin.sum_univ_succ, edge_zero, Complex.real_smul, mul_one,
      prepend, Fin.cons_zero, Fin.cons_succ] using hz

theorem mem_append :
    w ∈ body (append L l) r ↔ ∃ a ∈ Icc (-l) 0, ∃ t ∈ Icc (-L) 0,
      dist w ((∑ i : Fin m, t i • edgeVector (m+1) i.castSucc) +
        a • edgeVector (m+1) (Fin.last m)) < r := by
  rw [mem_body]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,hz⟩
    have hu (j : Fin (m+1)) : -append L l j ≤ x j ∧ x j ≤ 0 := ⟨hx.1 j,hx.2 j⟩
    have hh (i : Fin m) : -L i ≤ x i.castSucc ∧ x i.castSucc ≤ 0 := by
      simpa [append] using hu i.castSucc
    refine ⟨x (Fin.last m), by simpa [append] using hu (Fin.last m),fun i => x i.castSucc,
      ⟨fun i => (hh i).1,fun i => (hh i).2⟩, ?_⟩
    simpa only [centerMap_apply, Fin.sum_univ_castSucc] using hz
  · rintro ⟨a,ha,t,ht,hz⟩
    have hu (j : Fin (m+1)) : -append L l j ≤ append t a j ∧ append t a j ≤ 0 := by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa [append] using ha
      · simpa [append] using (show -L i ≤ t i ∧ t i ≤ 0 from ⟨ht.1 i,ht.2 i⟩)
    refine ⟨_,⟨append t a,⟨fun j => (hu j).1,fun j => (hu j).2⟩,rfl⟩,?_⟩
    simpa only [centerMap_apply, Fin.sum_univ_castSucc, append, Fin.snoc_castSucc,
      Fin.snoc_last] using hz

theorem extend_prepend (hl : 0 ≤ l) (hh : 0 ≤ h) (L : Fin m → ℝ) (r : ℝ) :
    extend (body (prepend l L) r) (-h) 0 = body (prepend (l+h) L) r := by
  ext z
  have he (s a : ℝ) (u : ℂ) :
      dist (z - (s:ℂ)) ((a:ℂ)+u) = dist z (((s+a:ℝ):ℂ)+u) := by
    rw [dist_eq_norm,dist_eq_norm,Complex.ofReal_add]
    congr 1
    ring
  constructor
  · rintro ⟨s,hs,hz⟩
    obtain ⟨a,ha,t,ht,hz⟩ := mem_prepend.mp hz
    exact mem_prepend.mpr ⟨s+a,⟨by linarith only [hs.1,ha.1],add_nonpos hs.2 ha.2⟩,t,ht,
      by rwa [← he]⟩
  · intro hz
    obtain ⟨x,hx,t,ht,hz⟩ := mem_prepend.mp hz
    let a := max x (-l)
    have ha : a ∈ Icc (-l) 0 := ⟨le_max_right _ _,max_le hx.2 (neg_nonpos.mpr hl)⟩
    have hs : x-a ∈ Icc (-h) 0 := by
      refine ⟨?_,sub_nonpos.mpr (le_max_left _ _)⟩
      unfold a
      rcases le_total x (-l) with ht'|ht'
      · rw [max_eq_right ht']; linarith only [hx.1]
      · rw [max_eq_left ht']; linarith only [hh]
    exact ⟨x-a,hs,mem_prepend.mpr ⟨a,ha,t,ht,by rwa [he,sub_add_cancel]⟩⟩

end UniqueCFT.Geometry.Polygon
end
