module

public import UniqueCFT.Entropy.Loop.Anchor.Split
public import UniqueCFT.Lattice.Inner.Rectangle.Limit
public import UniqueCFT.Lattice.PlaneRectangle
import Mathlib.Tactic.Linarith

/-! Physical funds for all six rectangles at the two contacts.
Every rectangle is fixed before the thermodynamic limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor.Layout

open UniqueCFT.Entropy.Partition Inner.Polygon.Rectangle Filter Set

variable {C d₀ δ L x y a b : ℝ}

theorem charge (h : PlaneRectangleDomination C d₀) (hC : 0 ≤ C)
    (hδ : 0 < δ) (hd : d₀ ≤ δ) (ω : Circle × ℂ)
    (hx : x < a) (hy : y < b) (hl : a-x ≤ L) (ht : b-y ≤ L) :
    ∀ᶠ n in atTop, Charge (planeBox n) (profile n)
      (position ω) x y a b δ (C * (1 + L/δ)) := by
  have hp := sub_pos.mpr hx
  filter_upwards [h ω x y (a-x) (b-y) δ hp.le (sub_pos.mpr hy).le
    (hp.trans_le (le_max_left _ _)) hδ hd] with n hn
  intro P Q hi ho
  have hp' {k} (hk : k ∈ clip (planeBox n) (position ω) P) :=
    hi _ ((mem_clip _ _).mp hk).2
  have hq' {k} (hk : k ∈ clip (planeBox n) (position ω) Q) :=
    ho _ ((mem_clip _ _).mp hk).2
  have he : Disjoint (clip (planeBox n) (position ω) P) (clip (planeBox n) (position ω) Q) := by
    refine Finset.disjoint_left.mpr fun _ hu hv => ?_
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hp' hu
    rcases hq' hv with w|w|w|w <;> linarith
  refine ⟨he,fun Z hZ => ?_⟩
  apply (hn.average hZ (Finset.sdiff_subset_sdiff (sub _ _ _) (Finset.Subset.refl Z))
    (Finset.sdiff_subset_sdiff (sub _ _ _) (Finset.Subset.refl Z))
    (he.mono Finset.sdiff_subset Finset.sdiff_subset)
    (fun _ hk => by simpa only [InRectangle,add_sub_cancel] using hp' (Finset.mem_sdiff.mp hk).1)
    (fun _ hk => by simpa only [Outside,add_sub_cancel] using hq' (Finset.mem_sdiff.mp hk).1)).trans
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (div_le_div_of_nonneg_right (max_le hl ht) hδ.le)) hC

variable (g : Layout)

def price (C : ℝ) := C * (1 + g.L/g.δ)

theorem fees (h : PlaneRectangleDomination C d₀) (hC : 0 ≤ C) (hd : d₀ ≤ g.δ)
    (ω : Circle × ℂ) :
    ∀ᶠ n in atTop, g.Fees (planeBox n) (profile n) (position ω) (g.price C) := by
  have hp := g.pos
  have hh := g.radius
  have ht := g.thin
  have hl := g.length
  have hx := g.wide
  have h₁ := charge (x := -23*g.d/4) (y := -3*g.d/2) (a := -17*g.d/4) (b := 0)
    (L := g.L) h hC g.pos hd ω (by linarith) (by linarith) (by linarith) (by linarith)
  have h₂ := charge (x := -11*g.d/2) (y := -5*g.d/4) (a := -9*g.d/2) (b := -2*g.δ)
    (L := g.L) h hC g.pos hd ω (by linarith) (by linarith) (by linarith) (by linarith)
  have h₃ := charge (x := -9*g.d/2) (y := -2*g.d) (a := g.X+6*g.d) (b := 0)
    (L := g.L) h hC g.pos hd ω (by linarith) (by linarith) (by linarith) (by linarith)
  filter_upwards [h₁,h₂,h₃] with n h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

def shift : ℂ := ⟨g.X,-g.Y⟩

theorem rev_eq (z : ℂ) : g.rev z = g.shift + rotation (-1) z := by
  rw [rotation_apply,Circle.coe_neg,Circle.coe_one,neg_one_mul,← sub_eq_add_neg]
  rfl

def reversed (ω : Circle × ℂ) : Circle × ℂ :=
  (-ω.1, (rotation (-ω.1)).symm g.shift + ω.2)

theorem position_rev (ω : Circle × ℂ) :
    position (g.reversed ω) = g.rev ∘ position ω := by
  funext i
  simp only [position,reversed,Function.comp_apply,rev_eq]
  rw [add_left_comm, map_add, LinearIsometryEquiv.apply_symm_apply]
  simp only [rotation_apply,Circle.coe_neg,Circle.coe_one,one_mul,neg_mul]

variable {g} {A B D : Set ℂ}

theorem Junction.box_bound (p : g.Junction A B D)
    (h : PlaneRectangleDomination C d₀) (hC : 0 ≤ C) (hd : d₀ ≤ g.δ) (ω : Circle × ℂ) :
    ∀ᶠ n in atTop, sum (profile n ∅)
      (clip (planeBox n) (position ω) A) (clip (planeBox n) (position ω) B)
      (clip (planeBox n) (position ω) D) ≤
      g.arm (planeBox n) (position ω) (profile n ∅) +
      g.arm (planeBox n) (position (g.reversed ω)) (profile n ∅) + 8*g.price C := by
  filter_upwards [g.fees h hC hd ω,g.fees h hC hd (g.reversed ω)] with n h₁ h₂
  rw [position_rev] at h₂ ⊢
  exact p.finite (Pinned.law _ _) h₁ h₂

end UniqueCFT.Entropy.Sweep.Anchor.Layout
end
