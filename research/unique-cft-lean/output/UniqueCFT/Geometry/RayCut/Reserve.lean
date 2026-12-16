module

public import UniqueCFT.Geometry.RayCut.Orbit
public import UniqueCFT.Geometry.Wedge.Unbounded
import UniqueCFT.Geometry.Wedge.Offset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform test regions for the table. A quadratic lower bound gives a
fixed open set in all opposite cuts. The stationary central disk and a
quadratic upper bound give a fixed open exterior, even after the cut
is raised by a bounded nonnegative profile. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RayCut

open Wedge Pulse Set

variable {g f : Profile} {C R : ℝ}

/-- The opposite side of a continuous subquadratic cut contains a point
spacelike to every member of a prescribed compact set. -/
theorem opposite_reserve (hc : Continuous g) (hg : Subquadratic g)
    {K : Set Point} (hk : IsCompact K) :
    ∃ p ∈ opposite g, ∀ y ∈ K, spacelike y p := by
  obtain ⟨s, hs⟩ := hk.exists_bound_of_continuousOn (continuous_fst.continuousOn)
  obtain ⟨v, hv⟩ := hk.exists_bound_of_continuousOn
    ((continuous_snd.comp continuous_snd).continuousOn)
  let q := |s| + 1
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨k, h⟩ := (hg.lift hc (by positivity : 0 < (q + 1)⁻¹)).lower
  have he : -g ≤ parabola (q + 1)⁻¹ 0 (-k) := by
    intro x
    have hx := h x
    simp only [Pi.add_apply, quad_apply] at hx
    simp only [Pi.neg_apply, parabola, sub_zero]
    linarith only [hx]
  let w := |v| + |k| + 1
  refine ⟨(-q, 0, -w), ?_, ?_⟩
  · apply region_anti he
    rw [region_parabola (by positivity), inv_inv]
    simp only [reflect, neg_neg, future, mem_ofPred_eq, sub_self,
      zero_pow (by decide : (2 : ℕ) ≠ 0), add_sub_cancel_left, mul_one]
    exact ⟨hq, lt_add_one _, by unfold w; linarith [abs_nonneg v, neg_le_abs k]⟩
  · intro y hy
    have h₁ : 0 < y.1 - -q := by
      have h' := hs y hy
      rw [Real.norm_eq_abs] at h'
      unfold q
      linarith [neg_le_abs y.1, le_abs_self s]
    have h₂ : 0 < y.2.2 - -w := by
      have h' := hv y hy
      change ‖y.2.2‖ ≤ v at h'
      rw [Real.norm_eq_abs] at h'
      unfold w
      linarith [neg_le_abs y.2.2, le_abs_self v, abs_nonneg k]
    exact add_pos_of_pos_of_nonneg (mul_pos h₁ h₂) (sq_nonneg _)

/-- An open common interior chosen using only the uniform lower envelope. -/
def inside (C : ℝ) := opposite (-(parabola C 0 C))

theorem inside_open (C : ℝ) : IsOpen (inside C) := isOpen_opposite _

theorem inside_nonempty (hC : 0 < C) : (inside C).Nonempty := by
  obtain ⟨p, hp⟩ := (Allowed.parabolic hC 0 C).nonempty
  exact ⟨reflect p, by simpa only [inside, opposite, mem_preimage, reflect_twice, neg_neg] using hp⟩

theorem inside_subset (hg : ∀ y, -C * (1 + y ^ 2) ≤ g y) : inside C ⊆ opposite g := by
  apply preimage_mono
  apply region_anti
  intro y
  simp only [Pi.neg_apply, neg_neg, parabola, sub_zero]
  linarith only [hg y]

/-- The central disk in the coordinates of the two cuts. -/
def central (R : ℝ) := place R ⁻¹' disk R

/-- A fixed open subset available throughout the plateau approximation. -/
def outside (R : ℝ) := central R ∩ region (parabola (2 * R)⁻¹ 0 (R / 8))

theorem outside_open (R : ℝ) : IsOpen (outside R) :=
  ((isOpen_disk R).preimage (continuous_place R)).inter (isOpen_region _)

theorem outside_nonempty (hR : 0 < R) : (outside R).Nonempty := by
  refine ⟨(R, 0, R), ?_, ?_⟩
  · rw [central, mem_preimage, mem_disk hR]
    simp only [place, sub_self, abs_zero, sub_zero, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact ⟨hR, mul_pos hR hR, mul_pos hR hR⟩
  · rw [region_parabola (by positivity), inv_inv]
    exact ⟨hR, by dsimp; linarith, by
      dsimp
      rw [sub_self, zero_pow (by decide)]
      exact mul_pos (by linarith) (by linarith)⟩

theorem outside_subset (hg : ∀ y, g y ≤ y ^ 2 / (2 * R))
    (hf : ∀ y, f y ≤ R / 8) : outside R ⊆ region (f + g) := by
  refine inter_subset_right.trans (region_anti ?_)
  intro y
  simp only [Pi.add_apply, parabola, sub_zero, ← div_eq_inv_mul]
  exact add_le_add (hf y) (hg y)

end UniqueCFT.Geometry.RayCut
end
