module

public import UniqueCFT.Lattice.Pinned.DiskGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Linear covering number for a thick circular layer.

Four sectors select the larger coordinate and its sign. The radial
coordinate has four bins. Only the smaller coordinate needs a number
of bins growing with the ratio of radius to layer thickness. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.PlaneShell

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Entropy

abbrev DiskIndex (R h : ℝ) :=
  Bool × Bool × Fin 4 × Fin (⌊2 * R / (10 * h) + 3⌋₊ + 1)

namespace Annulus

def bin (s : ℝ) (k : ℕ) (x : ℝ) : Prop :=
  (k : ℝ) * s ≤ x ∧ x < ((k : ℝ) + 1) * s

private theorem in_bin {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) :
    bin s ⌊x / s⌋₊ x :=
  ⟨(le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg hx hs.le)),
    (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one _)⟩

private theorem bin_width {x y s : ℝ} {k : ℕ} (hx : bin s k x) (hy : bin s k y) :
    |x - y| ≤ s := by
  rw [abs_le]
  constructor <;> linarith only [hx.1, hx.2, hy.1, hy.2]

end Annulus

open Annulus

def inDiskCell (ω : Circle × ℂ) (R h : ℝ) (p : DiskIndex R h) (i : Site) : Prop :=
  let z := diskPoint ω i
  |minor p.1 z| ≤ |major p.1 z| ∧
  (if p.2.1 then 0 ≤ major p.1 z else major p.1 z ≤ 0) ∧
  bin (8 * h) p.2.2.1.val (diskR ω R i + 15 * h) ∧
  bin (10 * h) p.2.2.2.val (minor p.1 z + R + 15 * h)

variable {ω : Circle × ℂ} {R h : ℝ} {i j : Site}

theorem exists_diskCell (hh : 0 < h) (hi : |diskR ω R i| ≤ 15 * h) :
    ∃ p : DiskIndex R h, inDiskCell ω R h p i := by
  let z := diskPoint ω i
  obtain ⟨axis, haxis⟩ : ∃ b, |minor b z| ≤ |major b z| := by
    rcases le_total |z.re| |z.im| with hxy | hxy
    · exact ⟨false, hxy⟩
    · exact ⟨true, hxy⟩
  obtain ⟨sign, hsign⟩ : ∃ b : Bool, if b then 0 ≤ major axis z else major axis z ≤ 0 := by
    rcases le_total 0 (major axis z) with hp | hp
    · exact ⟨true, hp⟩
    · exact ⟨false, hp⟩
  obtain ⟨hl, hu⟩ := abs_le.mp hi
  let s := diskR ω R i + 15 * h
  have hs : 0 ≤ s := by unfold s; linarith only [hl]
  have hk : ⌊s / (8 * h)⌋₊ < 4 := by
    apply (Nat.floor_lt (div_nonneg hs (by positivity))).mpr
    rw [div_lt_iff₀ (by positivity)]
    unfold s
    push_cast
    linarith only [hu, hh]
  have hm : |minor axis z| ≤ ‖z‖ := by
    cases axis
    · exact Complex.abs_re_le_norm _
    · exact Complex.abs_im_le_norm _
  have hm' : |minor axis z| ≤ R + 15 * h := by
    change ‖z‖ - R ≤ 15 * h at hu
    exact hm.trans (by linarith only [hu])
  let t := minor axis z + R + 15 * h
  have ht : 0 ≤ t := by unfold t; linarith only [(abs_le.mp hm').1]
  have he : t / (10 * h) ≤ 2 * R / (10 * h) + 3 := by
    rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
    unfold t
    linarith only [(abs_le.mp hm').2]
  refine ⟨(axis, sign, ⟨_, hk⟩, ⟨_, Nat.lt_succ_of_le (Nat.floor_mono he)⟩), haxis, hsign, ?_, ?_⟩
  · exact in_bin hs (by positivity)
  · exact in_bin ht (by positivity)

theorem inDiskCell.width (hh : 0 ≤ h) {p : DiskIndex R h}
    (hi : inDiskCell ω R h p i) (hj : inDiskCell ω R h p j) :
    |X ω i - X ω j| ≤ 30 * h ∧ |Y ω i - Y ω j| ≤ 30 * h := by
  refine sector_width hi.1 hj.1 hi.2.1 hj.2.1 hh ?_ ?_
  · simpa only [diskR, diskPoint, add_sub_add_right_eq_sub, sub_sub_sub_cancel_right] using
      bin_width hi.2.2.1 hj.2.2.1
  · simpa only [diskPoint, add_sub_add_right_eq_sub] using bin_width hi.2.2.2 hj.2.2.2

theorem disk_count (hR : 0 ≤ R) (hh : 0 < h) :
    (Fintype.card (DiskIndex R h) : ℝ) ≤ 124 * (1 + 2 * R / h) := by
  have hp : 0 ≤ 2 * R / (10 * h) := by positivity
  have hf := Nat.floor_le (show 0 ≤ 2 * R / (10 * h) + 3 by positivity)
  have he : 2 * R / h = 2 * R / (10 * h) * 10 := by field_simp
  simp only [DiskIndex, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  push_cast
  linarith only [hp, hf, he]

end UniqueCFT.PlaneShell
end
