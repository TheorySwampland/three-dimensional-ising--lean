module

public import UniqueCFT.Geometry.Wedge.Apex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Geometry of the truncated future cone

The centered null rotations are written with the symmetric central
phase. Rotating about the apex preserves the cone exactly.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge

open Set

private theorem depth_mono {p r : Point} (hr : 0 < r.1)
    (h : cover r ≤ cover p) : p.1 ≤ r.1 := by
  rw [cover_eq, cover_eq] at h
  have h₁ : r.1⁻¹ ≤ p.1⁻¹ := by
    refine curvature_le (c := r.2.2) (d := p.2.2) (z := p.2.1 - r.2.1) ?_
    intro y
    have hh := h (y + r.2.1)
    rw [parabola, parabola, add_sub_cancel_right,
      show y + r.2.1 - p.2.1 = y - (p.2.1 - r.2.1) by ring] at hh
    exact hh
  by_contra! hf
  have he := one_div_lt_one_div_of_lt hr hf
  rw [one_div, one_div] at he
  exact (not_lt.mpr h₁) he

theorem region_cover_eq {r : Point} (hr : 0 < r.1) :
    region (cover r) = future r := by
  refine Set.Subset.antisymm (fun p hp => ?_) (future_subset r)
  have hq := pos_of_mem hp
  obtain ⟨d, hd, he⟩ := earlier hp
  have hu : p.1+d ≤ r.1 := depth_mono hr (le_cover he)
  have ht : p.1 < r.1 := (lt_add_of_pos_right _ hd).trans_le hu
  have hv := sub_pos.mpr ht
  refine ⟨hq, ht, ?_⟩
  have hb := lt_cover hp ((r.1 * p.2.1 - p.1 * r.2.1) / (r.1-p.1))
  unfold cover at hb
  have hi : (r.2.1 - (r.1 * p.2.1 - p.1 * r.2.1) / (r.1-p.1))^2 / r.1 =
      (p.2.1 - (r.1 * p.2.1 - p.1 * r.2.1) / (r.1-p.1))^2 / p.1 +
      (p.2.1-r.2.1)^2 / (r.1-p.1) := by
    field_simp
    ring
  rw [hi] at hb
  exact (div_lt_iff₀ hv).mp (by linarith)

theorem region_parabola {a : ℝ} (ha : 0 < a) (z d : ℝ) :
    region (parabola a z d) = future (a⁻¹, z, d) := by
  have h := region_cover_eq (r := (a⁻¹, z, d)) (inv_pos.mpr ha)
  simpa only [cover_eq, inv_inv] using h

theorem region_quad {R : ℝ} (hR : 0 < R) :
    region (quad R⁻¹) = future (R, 0, 0) := by
  simpa only [quad, inv_inv] using region_parabola (inv_pos.mpr hR) 0 0

/-- Translation and null rotation with a prescribed central shift. -/
def nullMove (a b c : ℝ) (p : Point) : Point :=
  (p.1, p.2.1 + a - b*p.1, p.2.2 + 2*b*p.2.1 - b^2*p.1 + c)

def weylMove (a b : ℝ) := nullMove a b (a*b)

theorem nullMove_comp (a b c d e f : ℝ) (p : Point) :
    nullMove a b c (nullMove d e f p) =
      nullMove (a+d) (b+e) (c+f+2*b*d) p := by
  unfold nullMove
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> dsimp <;> ring

theorem weylMove_inv (a b : ℝ) (p : Point) :
    weylMove a b (weylMove (-a) (-b) p) = p := by
  rw [weylMove, weylMove, nullMove_comp, add_neg_cancel, add_neg_cancel,
    show a*b + -a * -b + 2*b * -a = 0 by ring]
  simp [nullMove]

theorem weylMove_product (a b d e : ℝ) (p : Point) :
    weylMove a b (weylMove d e p) =
      nullMove 0 0 (b*d-a*e) (weylMove (a+d) (b+e) p) := by
  unfold weylMove
  rw [nullMove_comp, nullMove_comp, zero_add, zero_add]
  congr 1
  ring

theorem nullMove_spacelike (a b c : ℝ) (p r : Point) :
    spacelike (nullMove a b c p) (nullMove a b c r) ↔ spacelike p r := by
  simp only [spacelike, nullMove]
  constructor <;> intro h <;> linarith

theorem pivot_mem_iff (R η : ℝ) (p : Point) :
    weylMove (R*η) η p ∈ future (R,0,0) ↔ p ∈ future (R,0,0) := by
  simp only [weylMove, nullMove, future, Set.mem_ofPred_eq, sub_zero]
  have he :
      (p.2.1 + R*η - η*p.1)^2 -
        (p.2.2 + 2*η*p.2.1 - η^2*p.1 + R*η*η) * (R-p.1) =
      p.2.1^2 - p.2.2 * (R-p.1) := by ring
  exact and_congr_right fun _ => and_congr_right fun _ => by
    rw [← sub_neg, he, sub_neg]

theorem pivot_image {R : ℝ} (hR : 0 < R) (η : ℝ) :
    weylMove (R*η) η '' region (quad R⁻¹) = region (quad R⁻¹) := by
  rw [region_quad hR]
  apply Set.Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact (pivot_mem_iff _ _ _).mpr hp
  · intro p hp
    refine ⟨weylMove (-(R*η)) (-η) p, ?_, weylMove_inv _ _ _⟩
    rw [← mul_neg]
    exact (pivot_mem_iff _ _ _).mpr hp

theorem apex_image {a : ℝ} (ha : 0 < a) (z d : ℝ) :
    nullMove z 0 d '' region (quad a) = region (parabola a z d) := by
  rw [quad, region_parabola ha, region_parabola ha]
  apply Set.Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    simpa [nullMove, future] using hp
  · intro p hp
    refine ⟨(p.1, p.2.1-z, p.2.2-d), ?_, ?_⟩
    · simpa [future] using hp
    · simp [nullMove]

end UniqueCFT.Geometry.Wedge
end
