module

public import UniqueCFT.Entropy.Loop.Anchor.Cut
public import UniqueCFT.Entropy.Loop.Anchor.Layout
import Mathlib.Tactic.Linarith

/-! Three ordinary, positively separated rectangle estimates fund
the entire auxiliary cut. Each estimate allows arbitrary pinning. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor.Layout

open Set Partition Inner.Polygon.Rectangle

variable {ι : Type*} [DecidableEq ι] {U : Finset ι}
    {S : Finset ι → Finset ι → ℝ} {pos : ι → ℂ}
    {g : Layout} {A B V : Set ℂ} {e : ℝ}

def Charge (U : Finset ι) (S : Finset ι → Finset ι → ℝ)
    (pos : ι → ℂ) (x y a b δ e : ℝ) : Prop :=
  ∀ P Q : Set ℂ, (∀ z ∈ P, x ≤ z.re ∧ z.re ≤ a ∧ y ≤ z.im ∧ z.im ≤ b) →
    (∀ z ∈ Q, z.re ≤ x-δ ∨ a+δ ≤ z.re ∨ z.im ≤ y-δ ∨ b+δ ≤ z.im) →
    Budget U S (clip U pos P) (clip U pos Q) e

structure Fees (g : Layout) (U : Finset ι) (S : Finset ι → Finset ι → ℝ)
    (pos : ι → ℂ) (e : ℝ) : Prop where
  outside : Charge U S pos (-23*g.d/4) (-3*g.d/2) (-17*g.d/4) 0 g.δ e
  through : Charge U S pos (-11*g.d/2) (-5*g.d/4) (-9*g.d/2) (-2*g.δ) g.δ e
  far : Charge U S pos (-9*g.d/2) (-2*g.d) (g.X+6*g.d) 0 g.δ e

theorem Side.guard_sep (h : g.Side A B V) :
    g.guard V ⊆ (V ∪ A ∪ B)ᶜ := by
  rintro z hz ((hv|ha)|hb)
  · exact hz.1 hv
  · linarith only [g.radius,hz.2.2.1,(h.inside (Or.inl ha)).1]
  · linarith only [g.radius,hz.2.2.1,(h.inside (Or.inr hb)).1]

theorem Side.guards (h : g.Side A B V) (c : g.Fees U S pos e) :
    Budget U S (clip U pos (g.guard V)) (clip U pos A ∪ clip U pos B) e := by
  rw [← clip_union]
  apply c.outside
  · exact fun _ hz => ⟨hz.2.1,hz.2.2.1,hz.2.2.2.1,
      hz.2.2.2.2.trans (neg_nonpos.mpr g.pos.le)⟩
  intro z hz
  exact Or.inr (Or.inl (by linarith only [(h.inside hz).1,g.thin,g.radius]))

theorem Side.through (h : g.Side A B V) (c : g.Fees U S pos e) :
    Budget U S (clip U pos (g.band V)) (U \ (clip U pos (g.guard V) ∪ clip U pos V)) e := by
  rw [← clip_union,← clip_compl]
  apply c.through
  · exact fun z hz => ⟨hz.1.2.1,hz.2,(h.side z hz.1).2.1,h.band z hz⟩
  intro z hz
  by_contra! hn
  exact hz (Or.inl ⟨fun hv => hz (Or.inr hv),
    by linarith only [hn.1,g.thin,g.radius],
    by linarith only [hn.2.1,g.thin,g.radius],
    by linarith only [hn.2.2.1,g.thin,g.radius],
    by linarith only [hn.2.2.2]⟩)

theorem Side.far (h : g.Side A B V) (c : g.Fees U S pos e) :
    Budget U S (clip U pos V \ clip U pos (g.keep V))
      ((clip U pos (g.keep V) \ clip U pos (g.band V)) ∪ clip U pos A ∪ clip U pos B) e := by
  rw [← clip_sdiff,← clip_sdiff,← clip_union,← clip_union]
  have hb : Budget U S (clip U pos (g.keep V \ g.band V ∪ A ∪ B))
      (clip U pos (V \ g.keep V)) e := by
    apply c.far
    · intro z hz
      rw [union_assoc] at hz
      rcases hz with hk|ha
      · obtain ⟨hx,hy,hz⟩ := h.side z hk.1
        exact ⟨le_of_not_ge fun he => hk.2 ⟨hk.1,he⟩,
          by linarith only [hx,g.wide,g.radius],by linarith only [hy,g.radius],hz.le⟩
      have hu := h.inside ha
      exact ⟨by linarith only [hu.1,g.radius],hu.2.1,hu.2.2.1.le,hu.2.2.2.le⟩
    intro z hz
    have hh : z.re < -11*g.d/2 ∨ g.d/2 < z.im := by
      by_contra! hn
      exact hz.2 ⟨hz.1,hn⟩
    exact hh.elim (fun hx => .inl (by linarith only [hx,g.thin,g.radius]))
      (fun hy => .inr (.inr (.inr (by linarith only [hy,g.thin,g.radius]))))
  exact ⟨hb.disjoint.symm,fun Z hZ => (info_symm _ _ _ _).trans_le (hb.bound Z hZ)⟩

theorem Side.cut (h : g.Side A B V) (c : g.Fees U S pos e) :
    Cut U S (clip U pos A) (clip U pos B) (clip U pos V) (clip U pos (g.keep V))
      (clip U pos (g.guard V)) (clip U pos (g.band V)) e := by
  refine ⟨sub _ _ _,sub _ _ _,sub _ _ _,?_,mono _ _ (fun _ hz => hz.1),?_,
    mono _ _ (fun _ hz => hz.1),h.guards c,h.through c,h.far c⟩
  · rw [← clip_union]
    exact disjoint _ _ h.other
  rw [← clip_union,← clip_union,← clip_compl]
  exact mono _ _ h.guard_sep

def arm (g : Layout) (U : Finset ι) (pos : ι → ℂ) (S : Finset ι → ℝ) :=
  cmi S (clip U pos g.right) (clip U pos g.disk) (clip U pos g.left)

theorem Side.bound (h : g.Side A B V) (l : Law U S) (c : g.Fees U S pos e) :
    cmi (S ∅) (clip U pos A) (clip U pos B) (clip U pos V) ≤ g.arm U pos (S ∅) + 4*e := by
  apply (h.cut c).contact l (mono _ _ h.active) _ (mono _ _ h.tangent) _ (disjoint _ _ g.apart)
  · rw [← clip_union]
    exact mono _ _ h.near
  rw [← clip_union,← clip_union]
  exact mono _ _ h.cover

end UniqueCFT.Entropy.Sweep.Anchor.Layout
end
