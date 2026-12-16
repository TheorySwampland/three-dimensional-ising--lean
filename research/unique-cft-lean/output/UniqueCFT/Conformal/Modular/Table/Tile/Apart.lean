module

public import UniqueCFT.Conformal.Modular.Table.Tile.Forward
public import UniqueCFT.Conformal.Modular.Table.Tile.Margin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The changed cut still contains the full terminal disk and the
whole remaining arm. In the frame at the terminal disk the changes
are to the left, so the initial pole controls the right arm there.
On the unmodified right side the actual trajectory supplies the test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table.Tile

open Geometry.Wedge Geometry.Pulse Geometry.RayCut Entropy.Pulse Entropy.PulseWord Set

variable {R h τ k : ℝ} (s : Speed R h τ k) {m : ℕ} {p : Point}

include s in
theorem unmove (m : ℕ) (p : Point) :
    weylMove (-(mark R h τ k m)) (-(tilt h τ k m))
        (railFrame R (transport h τ k (first m) p)) = railFrame R p := by
  rw [transport_first s, center_image, stepMove_comp, neg_add_cancel, stepMove_zero]

private theorem left_cover (hz : Geometry.Pulse.outside R true p) {y : ℝ} (hy : y ≤ 0) :
    y ^ 2 / (2*R) ≤ cover (railFrame R p) y := by
  have hR := (abs_nonneg _).trans_lt hz.1
  have hq := sub_pos.mpr (abs_lt.mp hz.1).2
  have hx : 0 ≤ p.2.1 := (Real.sqrt_nonneg _).trans hz.2.1.le
  have hs := (spacelike_railFrame R _ _).mpr (hz.2.2 R (right_mem_Icc.mpr (neg_le_self hR.le)))
  have he : 0 < (R - p.1) * (R - p.2.2) + p.2.1 ^ 2 := by
    simpa [railFrame, rim, spacelike, mul_comm] using hs
  have hl := (abs_lt.mp hz.1).1
  have ht : y ^ 2 / (2*R) ≤ y ^ 2 / (R - p.2.2) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hq (by linarith)
  refine ht.trans ?_
  simp only [railFrame, cover]
  rw [← sub_le_iff_le_add', le_div_iff₀ hq, sub_mul, div_mul_cancel₀ _ hq.ne']
  linarith only [he, mul_nonpos_of_nonneg_of_nonpos hx hy]

variable {F : Profile}

theorem finish_subset (hc : ∀ x, F x ≤ R/8)
    (hs : ∀ x, F x ≠ 0 → x ≤ mark R h τ k m - m*h/6)
    (hl : R/8 ≤ slack R k * (m*h/6)^2) :
    finish R h τ k (first m) ⊆ region (background s m + F) := by
  rintro _ ⟨_,⟨q,hq,rfl⟩,rfl⟩
  have hd : railFrame R q ∈ region (quad (2*R)⁻¹) := by
    apply tube_subset_region (mul_pos two_pos s.radius) (2*R)
    simpa [sweep, move_zero, place_eq_railFrame] using sweep_mem s.radius 0 hq
  have hq' : railFrame R q ∈ region (rebase (mark R h τ k m) (tilt h τ k m)
      (background s m + F)) := by
    refine region_anti (g := quad (2*R)⁻¹) ?_ hd
    intro x
    rw [quad_apply, ← div_eq_inv_mul]
    exact margin_long s m F hc hs hl x
  rw [← rebase_region] at hq'
  obtain ⟨y,hy,he⟩ := hq'
  have hj : Function.Injective (weylMove (-(mark R h τ k m)) (-(tilt h τ k m))) :=
    Function.LeftInverse.injective (weylMove_inv _ _)
  rwa [← hj (he.trans (unmove s m q).symm)]

theorem onward_subset (hc : ∀ x, F x ≤ R/8)
    (hs : ∀ x, F x ≠ 0 → x ≤ mark R h τ k m - m*h/6)
    (hl : R/8 ≤ slack R k * (m*h/6)^2) :
    onward R h τ k (first m) (tail m) ⊆ region (background s m + F) := by
  refine interior_maximal ?_ (open_onward _ _ _ _ _ _)
  intro p hp
  obtain ⟨_,⟨q,hq,rfl⟩,rfl⟩ := hp
  have hz : Geometry.Pulse.outside R true q := (show q ∈ rawArm R (duration h (tail m))
    true (pathBend h τ k (tail m)) (pathDrift h τ k (tail m)) from interior_subset hq).1
  let p := railFrame R (transport h τ k (first m) q)
  have ht : 0 < p.1 := sub_pos.mpr (abs_lt.mp hz.1).2
  refine ⟨ht, fun y => ?_⟩
  rcases le_or_gt y (mark R h τ k m) with hy | hy
  · let x := y - mark R h τ k m
    have hz' := (margin_long s m F hc hs hl x).trans (left_cover hz (sub_nonpos.mpr hy))
    rw [← unmove s m q, rebase_cover _ _ ht] at hz'
    simp only [rebase, x, sub_add_cancel] at hz'
    linarith only [hz']
  · have hF : F y = 0 := by
      by_contra h
      have hh := mul_nonneg (Nat.cast_nonneg m) s.step.le
      linarith only [hh, hs y h, hy]
    obtain ⟨a,rfl⟩ := (s.top (long m)).surjective y
    have h₁ : duration h (first m) ≤ a := by
      rw [first, duration_run]
      rw [← mark_eq s (le_refl m)] at hy
      exact (s.top (long m)).le_iff_le.mp hy.le
    have h₂ : p ∈ onward R h τ k (first m) (tail m) := ⟨_,⟨q,hq,rfl⟩,rfl⟩
    have he := forward_point s h₂ h₁
    change (s.upperProfile (long m) + F) _ ≤ cover p _
    rw [Pi.add_apply, hF, add_zero, cover, ← sub_le_iff_le_add', le_div_iff₀ ht]
    change spacelike p (0, s.top (long m) a, s.upperProfile (long m) (s.top (long m) a)) at he
    simp only [spacelike, sub_zero] at he
    linarith only [he]

end UniqueCFT.Modular.Table.Tile
end
