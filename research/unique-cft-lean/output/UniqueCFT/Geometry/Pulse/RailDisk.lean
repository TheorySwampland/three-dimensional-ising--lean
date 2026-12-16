module

public import UniqueCFT.Geometry.Pulse.RailChannel
public import UniqueCFT.Geometry.Pulse.RailCover
public import UniqueCFT.Geometry.Pulse.RailFrame
public import UniqueCFT.Geometry.Pulse.DevelopPlane
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Both stationary endpoint disks fit inside a channel whose rail gap is
at least its full height. The proof tests the open disk against each
profile at each transverse coordinate, including contacts at a pole.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Set Filter
open scoped Topology

open Wedge Metric

variable {a L : ℝ} {p q : Point}

variable {R e : ℝ}

private theorem disk_square {u x y : ℝ} (hu : 0 < u) (hu' : u < a)
    (hy : (y - e) ^ 2 < u * (a - u)) :
    (x - e) ^ 2 / a < u + (y - x) ^ 2 / u := by
  have ha := hu.trans hu'
  have ht : (y - e) ^ 2 / (a - u) < u := (div_lt_iff₀ (sub_pos.mpr hu')).mpr hy
  refine lt_of_le_of_lt ?_ (add_lt_add_left ht ((y - x) ^ 2 / u))
  have hv := sub_pos.mpr hu'
  field_simp
  linarith only [sq_nonneg ((a-u)*(y-x) + u*(y-e))]

theorem moved_plane_space (p q : Point) (R e : ℝ)
    (hp : p ∈ disk R)
    (ht : ∀ z : ℂ, ‖z‖ < R → spacelike (railFrame R (move e 0 0 (plane z))) q) :
    spacelike (railFrame R (move e 0 0 p)) q := by
  let y := move (-e) 0 0 (railFrame R q)
  have h (u : Point) : spacelike (railFrame R (move e 0 0 u)) q ↔ spacelike u y := by
    have he : railFrame R (move e 0 0 y) = q := by
      unfold y
      rw [move_comp]
      simp [move_zero]
    exact (show spacelike (railFrame R (move e 0 0 u)) q ↔
        spacelike (railFrame R (move e 0 0 u)) (railFrame R (move e 0 0 y))
      from by rw [he]).trans ((spacelike_railFrame _ _ _).trans (move_spacelike _ _ _ _ _))
  rw [h]
  rw [← develop_disk] at hp
  refine spacelike_of_shadow hp fun z hz => (h (plane z)).mp (ht z ?_)
  obtain ⟨hy, hx⟩ := plane_mem_disk.mp hz
  rw [width, Real.lt_sqrt (abs_nonneg _), sq_abs] at hx
  rw [← sq_lt_sq₀ (norm_nonneg _) ((abs_nonneg _).trans hy.le),
    Complex.sq_norm, Complex.normSq_apply]
  linarith only [hx]

private theorem disk_coord {z : ℂ} (hz : ‖z‖ < R) (e : ℝ) :
    0 < R - z.im ∧ R - z.im < 2 * R ∧
      (z.re + e - e) ^ 2 < (R - z.im) * (2 * R - (R - z.im)) := by
  have hy := (Complex.abs_im_le_norm z).trans_lt hz
  have he := (sq_lt_sq₀ (norm_nonneg z) ((norm_nonneg z).trans hz.le)).mpr hz
  rw [Complex.sq_norm, Complex.normSq_apply] at he
  exact ⟨by linarith [(abs_lt.mp hy).2], by linarith [(abs_lt.mp hy).1],
    by linarith only [he]⟩

namespace Rails

theorem diskAt_subset (s : Rails (2 * R) L)
    (hgap : ∀ x y, 2 * R ≤ s.k y - s.g x + (x - y) ^ 2 / (2 * R))
    (he : e ∉ Ioo 0 L) :
    railFrame R '' (move e 0 0 '' disk R) ⊆ s.channel := by
  have ho : IsOpen (move e 0 0 '' disk R) := by
    let f : Point ≃ₜ Point :=
      { toFun := move e 0 0
        invFun := move (-e) 0 0
        left_inv := by intro x; rw [move_comp]; simp [move_zero]
        right_inv := by intro x; rw [move_comp]; simp [move_zero]
        continuous_toFun := by unfold move; fun_prop
        continuous_invFun := by unfold move; fun_prop }
    exact f.isOpenMap _ (isOpen_disk _)
  refine s.subset_channel (isOpen_railFrame R ho) ?_ ?_ ?_
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hu := abs_lt.mp (mem_disk_iff.mp hp).1
    exact ⟨show 0 < R - p.2.2 by linarith, show R - p.2.2 < 2 * R by linarith⟩
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ x
    refine moved_plane_space _ _ _ _ hp fun z hz => ?_
    obtain ⟨hu, hu', hm⟩ := disk_coord hz e
    have he' := hgap x e
    rw [s.k_out e he] at he'
    have h : s.g x < R - z.im + (z.re + e - x) ^ 2 / (R - z.im) :=
      lt_of_le_of_lt (by linarith only [he']) (disk_square (x := x) hu hu' hm)
    rw [← sub_lt_iff_lt_add', lt_div_iff₀ hu] at h
    simp only [spacelike, railFrame, move, plane, zero_mul, mul_zero, sub_zero,
      zero_pow (by decide : 2 ≠ 0), add_zero]
    linarith only [h]
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ x
    refine moved_plane_space _ _ _ _ hp fun z hz => ?_
    obtain ⟨hu, hu', hm⟩ := disk_coord hz e
    have he' := hgap e x
    rw [s.g_out e he, sub_sq_comm e x] at he'
    have hv := sub_pos.mpr hu'
    have hv' : 2 * R - (R - z.im) < 2 * R := by linarith
    have hm' : (z.re + e - e) ^ 2 <
        (2 * R - (R - z.im)) * (2 * R - (2 * R - (R - z.im))) := by
      rw [sub_sub_cancel, mul_comm]
      exact hm
    have h : 2 * R - s.k x < 2 * R - (R - z.im) +
        (z.re + e - x) ^ 2 / (2 * R - (R - z.im)) :=
      lt_of_le_of_lt (by linarith only [he']) (disk_square (x := x) hv hv' hm')
    rw [← sub_lt_iff_lt_add', lt_div_iff₀ hv] at h
    simp only [spacelike, railFrame, move, plane, zero_mul, mul_zero, sub_zero,
      zero_pow (by decide : 2 ≠ 0), add_zero]
    linarith only [h]

end Rails

end UniqueCFT.Geometry.Pulse
end
