module

public import UniqueCFT.Geometry.Wedge.Cone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The open part of a truncated future cone left after cutting away
a translated closed future. The apex coordinate stays fixed when
the two positive cut parameters vary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RayCut

open Wedge Set

/-- Light-coordinate distance s from the apex with q-coordinate r. -/
def depth (r : ℝ) (p : Point) := r - p.1

/-- Height above the null boundary of the cone. -/
def height (r : ℝ) (p : Point) := p.2.2 - p.2.1 ^ 2 / depth r p

/-- The region 0 < s < a and 0 < v - x²/s < b, for s = r - q. -/
def tube (r a b : ℝ) : Set Point :=
  {p | 0 < depth r p ∧ depth r p < a ∧ 0 < height r p ∧ height r p < b}

variable {a a' b b' r : ℝ} {p : Point}

theorem mem_tube : p ∈ tube r a b ↔
    0 < r - p.1 ∧ r - p.1 < a ∧
    p.2.1 ^ 2 < p.2.2 * (r - p.1) ∧ (p.2.2 - b) * (r - p.1) < p.2.1 ^ 2 := by
  simp only [tube, height, depth, mem_ofPred_eq]
  refine and_congr_right fun h => and_congr_right fun _ => ?_
  rw [sub_pos, div_lt_iff₀ h, sub_lt_comm, lt_div_iff₀ h]

theorem isOpen_tube (r a b : ℝ) : IsOpen (tube r a b) := by
  have he : tube r a b = {p : Point | 0 < r - p.1 ∧ r - p.1 < a ∧
      p.2.1 ^ 2 < p.2.2 * (r - p.1) ∧ (p.2.2 - b) * (r - p.1) < p.2.1 ^ 2} :=
    Set.ext fun _ => mem_tube
  rw [he]
  simp only [Set.ofPred_and]
  refine IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ ?_)) <;>
    exact isOpen_lt (by fun_prop) (by fun_prop)

theorem tube_mono (ha : a ≤ a') (hb : b ≤ b') : tube r a b ⊆ tube r a' b' :=
  fun _ h => ⟨h.1, h.2.1.trans_le ha, h.2.2.1, h.2.2.2.trans_le hb⟩

theorem tube_subset_region (ha : 0 < a) (b : ℝ) :
    tube a a b ⊆ region (quad a⁻¹) := by
  rw [region_quad ha]
  intro p hp
  obtain ⟨h₁, h₂, h₃, _⟩ := mem_tube.mp hp
  exact ⟨by linarith, sub_pos.mp h₁, by simpa using h₃⟩

theorem translate_mem (d : ℝ) :
    p + (d, 0, 0) ∈ tube (r + d) a b ↔ p ∈ tube r a b := by
  simp [tube, depth, height]

theorem translate_tube (r a b d : ℝ) :
    (fun p => p + (d, 0, 0)) '' tube r a b = tube (r + d) a b := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (translate_mem d).mpr hx
  · intro hp
    refine ⟨p - (d, 0, 0), (translate_mem d).mp ?_, sub_add_cancel _ _⟩
    rwa [sub_add_cancel]

theorem translate_zero (r a b : ℝ) :
    (fun p => p + (r, 0, 0)) '' tube 0 a b = tube r a b := by
  rw [translate_tube, zero_add]

/-- Positive vertical translation preserves the containing cone, with
only the upper height increased. -/
theorem vertical_mem (hp : p ∈ tube r a b) {z : ℝ} (hz : 0 ≤ z) :
    nullMove 0 0 z p ∈ tube r a (b + z) := by
  have he : height r (nullMove 0 0 z p) = height r p + z := by
    simp [height, depth, nullMove]
    ring
  exact ⟨hp.1, hp.2.1, he.trans_gt (add_pos_of_pos_of_nonneg hp.2.2.1 hz),
    he.trans_lt (add_lt_add_left hp.2.2.2 z)⟩

theorem vertical_subset_region (ha : 0 < a) (b : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    nullMove 0 0 z '' tube a a b ⊆ region (quad a⁻¹) := by
  rintro _ ⟨_, hp, rfl⟩
  exact tube_subset_region ha _ (vertical_mem hp hz)

end UniqueCFT.Geometry.RayCut
end
