module

public import UniqueCFT.Entropy.Loop.Anchor.Fee
import Mathlib.Tactic.Linarith

/-! Split the full exterior once. On the second half use purity to
replace the conditioning side by the opposite side. Equalities at the
dividing height are assigned to the first half only. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor.Layout

open Set Partition Inner.Polygon.Rectangle

variable {ι : Type*} [DecidableEq ι] {U : Finset ι}
    {S : Finset ι → Finset ι → ℝ} {pos : ι → ℂ}
    {g : Layout} {A B D V : Set ℂ} {e : ℝ}

def level (g : Layout) (x : ℝ) :=
  -g.Y/2 + if x ≤ 0 then -g.d else if g.X ≤ x then g.d else 0

theorem level_rev (g : Layout) (x : ℝ) :
    g.level (g.X-x) = -g.Y - g.level x := by
  unfold level
  split_ifs <;> linarith [g.wide]

/-- A test for the common geometry, phrased using just one side.
The other side is identified by a half turn. -/
structure Edge (g : Layout) (A B D : Set ℂ) : Prop where
  inside : A ∪ B ⊆ g.box
  tangent : g.disk ⊆ B
  active : ∀ z ∈ A, 0 ≤ z.re
  middle : ∀ z : ℂ, 0 < z.re → z.re < g.X → -g.Y/2 ≤ z.im → z.im ≤ g.d/2 →
    z ∈ A ∪ B ∪ D
  outside : ∀ z : ℂ, -11*g.d/2 ≤ z.re → z.re ≤ 0 → 0 ≤ z.im → z.im ≤ g.d/2 →
    z ∈ A ∪ B ∪ D
  guard : ∀ z : ℂ, -11*g.d/2 ≤ z.re → z.re ≤ -9*g.d/2 → -2*g.δ < z.im → z.im ≤ g.d/2 →
    z ∈ A ∪ B ∪ D

structure Junction (g : Layout) (A B D : Set ℂ) : Prop where
  ab : Disjoint A B
  ad : Disjoint A D
  bd : Disjoint B D
  lower : g.Edge A B D
  upper : g.Edge (g.flip A) (g.flip D) (g.flip B)

theorem Edge.side (h : g.Edge A B D) (ha : Disjoint A B)
    (hv : Disjoint V (A ∪ B ∪ D)) (ht : ∀ z ∈ V, g.level z.re ≤ z.im) :
    g.Side A B V := by
  refine ⟨ha,hv.mono_right subset_union_left,h.inside,h.tangent,h.active,?_,?_⟩
  · intro z hz
    have hl := ht z hz.1
    have hx : z.re ≤ 0 := by
      by_contra! hx
      rw [level,ite_eq_right hx.not_ge] at hl
      by_cases hh : g.X ≤ z.re
      · rw [ite_eq_left hh] at hl
        linarith only [hl,g.short,g.radius,hz.2.2]
      rw [ite_eq_right hh,add_zero] at hl
      exact disjoint_left.mp hv hz.1 (h.middle z hx (lt_of_not_ge hh) hl hz.2.2)
    rw [level,ite_eq_left hx] at hl
    exact ⟨hx,by linarith only [hl,g.short,g.radius],
      lt_of_not_ge fun hy => disjoint_left.mp hv hz.1 (h.outside z hz.2.1 hx hy hz.2.2)⟩
  intro z hz
  exact le_of_not_gt fun hy => disjoint_left.mp hv hz.1.1
    (h.guard z hz.1.2.1 hz.2 hy hz.1.2.2)

theorem Junction.parts (h : g.Junction A B D) :
    ∃ V W, g.Side A B V ∧ g.Side (g.flip A) (g.flip D) (g.flip W) ∧
      Disjoint V (A ∪ B ∪ D) ∧ Disjoint W (A ∪ B ∪ D) ∧
      Disjoint V W ∧ A ∪ B ∪ D ∪ V ∪ W = univ := by
  let V := {z : ℂ | z ∉ A ∪ B ∪ D ∧ g.level z.re ≤ z.im}
  let W := {z : ℂ | z ∉ A ∪ B ∪ D ∧ z.im < g.level z.re}
  have hv : Disjoint V (A ∪ B ∪ D) := disjoint_left.mpr fun _ hz => hz.1
  have hw : Disjoint W (A ∪ B ∪ D) := disjoint_left.mpr fun _ hz => hz.1
  refine ⟨V,W,h.lower.side h.ab hv (fun _ hz => hz.2),h.upper.side ?_ ?_ ?_,hv,hw,
    disjoint_left.mpr (fun _ hz hu => hu.2.not_ge hz.2),?_⟩
  · exact disjoint_left.mpr fun _ hz hu => disjoint_left.mp h.ad hz hu
  · apply disjoint_left.mpr
    rintro z hz ((ha|hd)|hb)
    · exact hz.1 (Or.inl (Or.inl ha))
    · exact hz.1 (Or.inr hd)
    exact hz.1 (Or.inl (Or.inr hb))
  · intro z hz
    have ht : -g.Y-z.im < g.level (g.X-z.re) := hz.2
    rw [level_rev] at ht
    linarith only [ht]
  ext z
  simp only [V,W,mem_union,mem_ofPred_eq,mem_univ,iff_true]
  grind

omit [DecidableEq ι] in
theorem clip_rev (U : Finset ι) (pos : ι → ℂ) (g : Layout) (A : Set ℂ) :
    clip U (g.rev ∘ pos) (g.flip A) = clip U pos A := by
  ext i
  rw [mem_clip,mem_clip,Function.comp_apply,flip,mem_preimage,rev_rev]

theorem split_cost {A B D V W : Finset ι} {S : Finset ι → ℝ}
    (h : PureOn S U)
    (hab : Disjoint A B) (had : Disjoint A D) (hbd : Disjoint B D)
    (hv : Disjoint V (A ∪ B ∪ D)) (hw : Disjoint W (A ∪ B ∪ D))
    (hd : Disjoint V W) (hu : A ∪ B ∪ D ∪ V ∪ W = U) :
    S (A ∪ B) - S B + (S (A ∪ D) - S D) = cmi S A B V + cmi S A D W := by
  have h₁ : S (B ∪ V) = S (A ∪ D ∪ W) := h _ _
    (by grind [Finset.disjoint_left]) (by rw [← hu]; ac_rfl)
  have h₂ : S (A ∪ B ∪ V) = S (D ∪ W) := h _ _
    (by grind [Finset.disjoint_left]) (by rw [← hu]; ac_rfl)
  rw [cmi,cmi,h₁,h₂]
  ring

def sum (S : Finset ι → ℝ) (A B D : Finset ι) :=
  S (A ∪ B) - S B + (S (A ∪ D) - S D)

theorem Junction.finite (h : g.Junction A B D) (l : Law U S)
    (c : g.Fees U S pos e) (k : g.Fees U S (g.rev ∘ pos) e) :
    sum (S ∅) (clip U pos A) (clip U pos B) (clip U pos D) ≤
      g.arm U pos (S ∅) + g.arm U (g.rev ∘ pos) (S ∅) + 8*e := by
  obtain ⟨V,W,h₁,h₂,hv,hw,hd,hu⟩ := h.parts
  have hp : PureOn (S ∅) U := by simpa using l.pure ∅ (Finset.empty_subset _)
  have ht := split_cost hp (disjoint U pos h.ab) (disjoint U pos h.ad) (disjoint U pos h.bd)
    (V := clip U pos V) (W := clip U pos W)
    (by rw [← clip_union,← clip_union]; exact disjoint _ _ hv)
    (by rw [← clip_union,← clip_union]; exact disjoint _ _ hw) (disjoint _ _ hd)
    (by rw [← clip_union,← clip_union,← clip_union,← clip_union,hu]; ext; simp [mem_clip])
  have hh := h₂.bound l k
  rw [clip_rev,clip_rev,clip_rev] at hh
  rw [sum,ht]
  linarith only [hh,h₁.bound l c]

end UniqueCFT.Entropy.Sweep.Anchor.Layout
end
