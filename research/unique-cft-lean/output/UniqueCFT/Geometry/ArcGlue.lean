module

public import UniqueCFT.Geometry.ArcLipschitz

/-! Attach the two unchanged sides of the disk to a bounded-slope
replacement segment, and extend the upper edge to a global chart. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Real Set

def diskSide (T b : ℝ) : Set Plane :=
  {z | |z.1| ≤ T / 2 ∧ (z.1 ≤ 0 ∨ b ≤ z.1) ∧ 0 < z.2 ∧ square z = T ^ 2}

namespace diskSide

variable {T b : ℝ} {z : Plane} {s : Set Plane} {q : Plane}

theorem steep (h : z ∈ diskSide T b) : |z.1| ≤ z.2 := by
  obtain ⟨hx, _, hy, he⟩ := h
  have h₁ := sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
  rw [← sq_le_sq₀ (abs_nonneg _) hy.le, sq_abs]
  unfold square dot at he
  linarith only [he, h₁, sq_nonneg T]

theorem lip (T b : ℝ) : UnitSlope (diskSide T b) :=
  fun _ hx _ hy => UnitSlope.chord (steep hx) (steep hy)
    (add_pos hx.2.2.1 hy.2.2.1) (hx.2.2.2.trans hy.2.2.2.symm)

theorem edge (hT : 0 < T) {x : ℝ} (hx : |x| ≤ T / 2) (hb : x ≤ 0 ∨ b ≤ x) :
    (x, diskHeight T x) ∈ diskSide T b := by
  have h₁ := sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
  have he : 0 < T ^ 2 - x ^ 2 := by linarith only [h₁, sq_pos_of_pos hT]
  refine ⟨hx, hb, sqrt_pos_of_pos he, ?_⟩
  change x * x + √(T ^ 2 - x ^ 2) * √(T ^ 2 - x ^ 2) = T ^ 2
  rw [mul_self_sqrt he.le]
  ring

theorem attach (h : GraphSpan s (0,T) q) (hs : UnitSlope s)
    (hp : (0,T) ∈ diskSide T q.1) (hq : q ∈ diskSide T q.1) :
    UnitSlope (s ∪ diskSide T q.1) := by
  have hd := lip T q.1
  have hm {x y : Plane} (hx : x ∈ s) (hy : y ∈ diskSide T q.1) :
      |x.2 - y.2| ≤ |x.1 - y.1| := by
    rcases hy.2.1 with hl | hr
    · rw [abs_sub_comm, abs_sub_comm x.1]
      exact UnitSlope.cross hl (h.bounds hx).1 (hd hy hp) (hs h.start hx)
    exact UnitSlope.cross (h.bounds hx).2 hr (hs hx h.finish) (hd hq hy)
  rintro x (hx | hx) y (hy | hy)
  · exact hs hx hy
  · exact hm hx hy
  · rw [abs_sub_comm, abs_sub_comm x.1]
    exact hm hy hx
  exact hd hx hy

end diskSide

def CapGraph.Traces (g : CapGraph) (s : Set Plane) : Prop := ∀ z ∈ s, g.height z.1 = z.2

theorem GraphSpan.cap {T : ℝ} {s : Set Plane} {q : Plane}
    (h : GraphSpan s (0,T) q) (hs : UnitSlope s) (hT : 0 < T)
    (hb : q.1 ≤ T / 4) (hy : 0 < q.2) (hq : square q = T ^ 2) :
    ∃ g : CapGraph, g.T = T ∧ g.b = q.1 ∧ g.Traces s := by
  have hp : (0,T) ∈ diskSide T q.1 := by
    refine ⟨?_, Or.inl le_rfl, hT, ?_⟩
    · simpa using (half_pos hT).le
    simp [square, dot, sq]
  have hw : 0 < q.1 := h.increasing
  have ht : q ∈ diskSide T q.1 :=
    ⟨by rw [abs_of_pos hw]; linarith, Or.inr le_rfl, hy, hq⟩
  obtain ⟨f, hf, he⟩ := (diskSide.attach h hs hp ht).height
  have hh : ∀ x, |x| ≤ T / 2 → (x ≤ 0 ∨ q.1 ≤ x) → f x = diskHeight T x :=
    fun x hx hu => he _ (Or.inr (diskSide.edge hT hx hu))
  exact ⟨⟨T, q.1, f, hT, hw, hb, hf, he _ (Or.inl h.start), hh⟩, rfl, rfl,
    fun z hz => he z (Or.inl hz)⟩

end UniqueCFT.Geometry
end
