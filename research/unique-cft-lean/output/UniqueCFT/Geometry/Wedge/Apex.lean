module

public import UniqueCFT.Geometry.Wedge.Coordinate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive parabolic majorants of a null profile

A cut is covered by ordinary truncated future cones. When a positive
quadratic is added, the covering cones may all be chosen to have strictly
larger curvature than that quadratic.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge

open Set

def parabola (a z d : ℝ) (y : ℝ) := d + a * (y - z)^2

def quad (a : ℝ) := parabola a 0 0

def IsParabola (f : ℝ → ℝ) : Prop :=
  ∃ a z d, 0 < a ∧ f = parabola a z d

theorem quad_apply (a y : ℝ) : quad a y = a * y^2 := by simp [quad, parabola]

theorem cover_eq (r : Point) : cover r = parabola r.1⁻¹ r.2.1 r.2.2 := by
  funext y
  simp only [cover, parabola, div_eq_inv_mul, sub_sq_comm r.2.1 y]

theorem isParabola_cover {r : Point} (hr : 0 < r.1) : IsParabola (cover r) :=
  ⟨_, _, _, inv_pos.mpr hr, cover_eq r⟩

/-- Future of r before the cut plane. -/
def future (r : Point) : Set Point :=
  {p | 0 < p.1 ∧ p.1 < r.1 ∧ (p.2.1 - r.2.1)^2 < (p.2.2 - r.2.2) * (r.1 - p.1)}

theorem isOpen_future (r : Point) : IsOpen (future r) := by
  have hp : Continuous (fun p : Point => p.1) := continuous_fst
  have hx : Continuous (fun p : Point => p.2.1) := continuous_fst.comp continuous_snd
  have hv : Continuous (fun p : Point => p.2.2) := continuous_snd.comp continuous_snd
  exact (isOpen_lt continuous_const hp).inter ((isOpen_lt hp continuous_const).inter
    (isOpen_lt ((hx.sub continuous_const).pow 2)
      ((hv.sub continuous_const).mul (continuous_const.sub hp))))

theorem transverse_bound {q R : ℝ} (hq : 0 < q) (hR : q < R) (x y z : ℝ) :
    (z - y)^2 / R ≤ (x - z)^2 / (R - q) + (x - y)^2 / q := by
  have hr := hq.trans hR
  have ha := sub_pos.mpr hR
  field_simp
  nlinarith only [sq_nonneg (R * (x - y) + q * (y - z))]

theorem future_subset (r : Point) : future r ⊆ region (cover r) := by
  refine interior_maximal ?_ (isOpen_future r)
  intro p hp
  obtain ⟨hq, hr, hv⟩ := hp
  have hd := (div_lt_iff₀ (sub_pos.mpr hr)).mpr hv
  refine ⟨hq, fun y => ?_⟩
  dsimp [cover]
  linarith only [hd, transverse_bound hq hr p.2.1 y r.2.1]

theorem mem_future_earlier {p : Point} (hq : 0 < p.1) {d : ℝ} (hd : 0 < d) :
    p ∈ future (p.1 + d, p.2.1, p.2.2 - d) := by
  refine ⟨hq, lt_add_of_pos_right _ hd, ?_⟩
  dsimp
  nlinarith only [mul_self_pos.mpr hd.ne']

theorem exists_parabola {f : ℝ → ℝ} {p : Point} (hp : p ∈ region f) :
    ∃ r, IsParabola r ∧ f ≤ r ∧ p ∈ region r := by
  obtain ⟨d, hd, he⟩ := earlier hp
  exact ⟨_, isParabola_cover (pos_of_mem he), le_cover he,
    future_subset _ (mem_future_earlier (pos_of_mem hp) hd)⟩

/-- A positive opening cannot be bounded by a quadratic of lower curvature. -/
theorem curvature_le {a b c d z : ℝ}
    (h : ∀ y : ℝ, c + a * y^2 ≤ d + b * (y - z)^2) : a ≤ b := by
  by_contra! hab
  have hpos := sub_pos.mpr hab
  let u := (d - c + b * z^2) / (a - b)
  have hu : (a - b) * u = d - c + b * z^2 := by
    dsimp [u]
    field_simp
  have hh : u < (u+1)^2 := by nlinarith [sq_nonneg (u + 1/2)]
  have he := mul_lt_mul_of_pos_left hh hpos
  rw [hu] at he
  linarith only [he, h (u+1), h (-(u+1))]

theorem curvature_gt {f : ℝ → ℝ} {p : Point} {t k : ℝ} (hk : ∀ x, k ≤ f x)
    (hp : p ∈ region (f + quad t)) : t < p.1⁻¹ := by
  obtain ⟨u, hu, he⟩ := earlier hp
  have hb := le_cover he
  rw [cover_eq] at hb
  have hh : t ≤ (p.1 + u)⁻¹ := by
    refine curvature_le (c := k) (d := p.2.2-u) (z := p.2.1) ?_
    intro y
    specialize hb y
    simp only [Pi.add_apply, quad_apply, parabola] at hb
    exact (add_le_add_left (hk y) _).trans hb
  apply hh.trans_lt
  simpa only [one_div] using
    (one_div_lt_one_div_of_lt (pos_of_mem hp) (lt_add_of_pos_right _ hu))

/-- Completing the square after subtracting a smaller positive quadratic. -/
theorem split_parabola {a t : ℝ} (h : t < a) (z d : ℝ) :
    ∃ r, IsParabola r ∧ parabola a z d = r + quad t := by
  have hn := (sub_pos.mpr h).ne'
  refine ⟨parabola (a-t) (a*z/(a-t)) (d - a*t*z^2/(a-t)),
    ⟨_, _, _, sub_pos.mpr h, rfl⟩, ?_⟩
  funext y
  rw [Pi.add_apply, quad_apply]
  unfold parabola
  field_simp
  ring

theorem exists_shifted_parabola {f : ℝ → ℝ} {p : Point} {t k : ℝ}
    (hk : ∀ x, k ≤ f x) (hp : p ∈ region (f + quad t)) :
    ∃ r, IsParabola r ∧ f ≤ r ∧ p ∈ region (r + quad t) := by
  obtain ⟨u, hu, he⟩ := earlier hp
  have hh := curvature_gt hk he
  obtain ⟨r, hr, hsplit⟩ := split_parabola hh p.2.1 (p.2.2-u)
  have hc : cover (p.1 + u, p.2.1, p.2.2-u) = r + quad t :=
    (cover_eq _).trans hsplit
  refine ⟨r, hr, ?_, ?_⟩
  · have hb := le_cover he
    rw [hc] at hb
    exact fun y => le_of_add_le_add_right (a := quad t y) (hb y)
  · rw [← hc]
    exact future_subset _ (mem_future_earlier (pos_of_mem hp) hu)

end UniqueCFT.Geometry.Wedge
end
