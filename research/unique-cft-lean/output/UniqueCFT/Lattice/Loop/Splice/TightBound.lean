module

public import UniqueCFT.Lattice.Loop.Splice.Tail
public import UniqueCFT.Entropy.Splice.TightReading
import Mathlib.Tactic.Linarith

/-! Two fixed-radius contacts dominate the full price of one
two-sided change of conditioning. Both wings have a genuine
circular cap at the anchor so the cut has positive transverse room. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Anchor Set Metric Filter QFTModel.Ising3D

variable {g : Bend} {r b ε C : ℝ} {N : ℕ → ℝ}

private theorem detach {A X T : Set ℂ} (hi : A ⊆ T) (hd : Disjoint A X) :
    T \ X = A ∪ T \ (X ∪ A) := by
  ext z
  constructor
  · intro hz
    exact or_iff_not_imp_left.mpr fun ha => ⟨hz.1,not_or.mpr ⟨hz.2,ha⟩⟩
  rintro (ha|hx)
  · exact ⟨hi ha,disjoint_left.mp hd ha⟩
  exact ⟨hx.1,fun hh => hx.2 (Or.inl hh)⟩

private theorem cut {A B D V T : Set ℂ} (ha : A ⊆ T) (hd : D ⊆ T)
    (ha' : Disjoint A B) (hd' : Disjoint D A) (hb' : Disjoint D B)
    (hv : V ⊆ (A ∪ B ∪ D)ᶜ) :
    let W := T \ (B ∪ A ∪ V ∪ D)
    T \ (B ∪ V) = D ∪ A ∪ W ∧ T \ (B ∪ A ∪ V) = D ∪ W := by
  have hv' : Disjoint (A ∪ B ∪ D) V := disjoint_left.mpr fun _ h₁ h₂ => hv h₂ h₁
  have h₁ : Disjoint A (B ∪ V) := disjoint_union_right.mpr
    ⟨ha',hv'.mono_left (subset_union_left.trans subset_union_left)⟩
  have h₂ : Disjoint D (B ∪ A ∪ V) := disjoint_union_right.mpr
    ⟨disjoint_union_right.mpr ⟨hb',hd'⟩,hv'.mono_left subset_union_right⟩
  refine ⟨?_,detach hd h₂⟩
  rw [detach ha h₁,union_right_comm B V A,detach hd h₂,← union_assoc,union_comm A D]

namespace Guard

variable (h : Guard g r b) (ν : CriticalState) (hN : Tendsto N atTop atTop)
    (hp : ∀ n, 0 < N n)
include h hN hp

theorem compare_tight (he : 0 < ε) :
    ∀ᶠ L in atTop, ∀ᶠ n in atTop,
      exchange (planeEntropy ν) (magnify (N n) g.active)
          (magnify (N n) (g.filled r)) (magnify (N n) (g.flip (g.filled r))) <
        2*Curve.reading (planeEntropy ν) (N n) (ball 0 r) (tail g r b L) (head g r b) + ε := by
  let A := g.active
  let B := g.filled r
  let D := g.flip B
  let V := retain g r b
  let X := B ∪ A ∪ V
  have ha : Window A := g.window_active
  have hb : Window B := g.window_filled r
  have hd : Window D := g.window_far r
  have hv : Window V := h.window_retain
  have hx : Window X := (hb.union ha).union hv
  obtain ⟨R,hR,ht⟩ := tail_average ν hN hp hx hd he
  let T := ball (0 : ℂ) R
  let W := T \ (X ∪ D)
  have hw : Window W := (window_ball _ _).sdiff (hx.union hd)
  have hr : g.flip W ⊆ refuge g r b := by
    intro z hz
    change g.rev z ∈ W at hz
    have hu : g.rev z ∈ free g r := by
      rintro ((hu|hu)|hu)
      · exact hz.2 (Or.inl (Or.inl (Or.inr hu)))
      · exact hz.2 (Or.inl (Or.inl (Or.inl hu)))
      exact hz.2 (Or.inr hu)
    have hm : g.rev z ∈ g.flip (refuge g r b) := by
      by_contra hm
      exact hz.2 (Or.inl (Or.inr ⟨hu,hm⟩))
    change g.rev (g.rev z) ∈ refuge g r b at hm
    rwa [Layout.rev_rev] at hm
  have hi : X ⊆ T := subset_closure.trans (subset_union_left.trans hR)
  have hk : B ∪ V ⊆ T := (union_subset_union subset_union_left Subset.rfl).trans hi
  have hs : A ⊆ T := (subset_union_right.trans subset_union_left).trans hi
  obtain ⟨hu,hu'⟩ := cut hs (subset_union_right.trans hR) h.reserve.near h.reserve.far.symm
    h.reserve.sides.symm (show V ⊆ (A ∪ B ∪ D)ᶜ from sdiff_subset)
  filter_upwards [h.wing_tight hv h.retain_cover,h.wing_tight (flip_window g hw) hr] with L h₁ h₂
  filter_upwards [ht] with n hn
  have hw' := h₂ (planeEntropy_submodular ν) (planeEntropy_translation ν) (hp n)
  rw [← rotated (planeEntropy_translation ν) (hp n) g r hw] at hw'
  have he' := truncated (S := planeEntropy ν) (regionEntropy_exteriorMonotone (planeLaw ν))
    (planeEntropy_empty ν) (hp n) ha hb hd hv hw (window_ball _ _) hk hu hu'
  refine he'.trans_lt (add_lt_add_of_le_of_lt ?_ hn)
  rw [two_mul]
  exact add_le_add (h₁ (planeEntropy_submodular ν) (planeEntropy_translation ν) (hp n)) hw'

theorem bound_tight (hc : 0 < C)
    (hk : ∃ᶠ L in atTop, ∀ᶠ n in atTop,
      Curve.reading (planeEntropy ν) (N n) (ball 0 r) (tail g r b L) (head g r b) < C) :
    ∀ᶠ n in atTop, exchange (planeEntropy ν) (magnify (N n) g.active)
      (magnify (N n) (g.filled r)) (magnify (N n) (g.flip (g.filled r))) < 3*C := by
  obtain ⟨L,hL,hL'⟩ := (hk.and_eventually (h.compare_tight ν hN hp hc)).exists
  filter_upwards [hL,hL'] with n h₁ h₂
  linarith only [h₁,h₂]

end Guard
end UniqueCFT.Entropy.Sweep.Splice
end
