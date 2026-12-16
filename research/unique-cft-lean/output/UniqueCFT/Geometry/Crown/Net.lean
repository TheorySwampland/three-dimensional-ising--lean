module

public import UniqueCFT.Geometry.Crown.Separation
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Range
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A square mesh of side δ/10 covers a region of radius 2R with
at most 1600 (1+R/δ)² disks of radius δ/5. Keep only occupied cells,
so that the other region is outside every quadrupled disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Crown.Layout

open Finset

variable (g : Layout)

private def slot (x : ℝ) := ⌊(x + 2*g.R) / (g.δ/10)⌋₊

private def index (z : ℂ) := (g.slot z.re,g.slot z.im)

private def lower (i : ℕ) := i * (g.δ/10) - 2*g.R

private def point (i : ℕ × ℕ) : ℂ := ⟨g.lower i.1,g.lower i.2⟩

private theorem rounding {x : ℝ} (hx : |x| ≤ 2*g.R) :
    |x - g.lower (g.slot x)| ≤ g.δ/10 := by
  have hp : 0 < g.δ/10 := div_pos g.positive (by norm_num)
  have hq : 0 ≤ x + 2*g.R := by linarith only [(abs_le.mp hx).1]
  have hl := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hq hp.le))
  have hu := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one ((x + 2*g.R) / (g.δ/10)))
  rw [abs_le,lower,slot]
  constructor <;> linarith only [hp,hl,hu]

private theorem snapped {z : ℂ} (hz : ‖z‖ ≤ 2*g.R) :
    ‖z - g.point (g.index z)‖ ≤ g.δ/5 := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im]
  change |z.re - g.lower (g.slot z.re)| + |z.im - g.lower (g.slot z.im)| ≤ _
  linarith only [g.rounding ((Complex.abs_re_le_norm z).trans hz),
    g.rounding ((Complex.abs_im_le_norm z).trans hz)]

private theorem slot_bound {x : ℝ} (hx : |x| ≤ 2*g.R) :
    g.slot x < ⌊40 * (g.R / g.δ)⌋₊ + 1 := by
  apply Nat.lt_succ_of_le
  apply Nat.floor_mono
  have hp := g.positive
  rw [div_le_iff₀ (by positivity),show 40 * (g.R / g.δ) * (g.δ/10) = 4*g.R by field_simp; ring]
  linarith only [(abs_le.mp hx).2]

variable {ι : Type*} (p : ι → ℂ) (A : Finset ι)

private theorem cell_count (h : ∀ i ∈ A, ‖p i‖ ≤ 2*g.R) :
    ((A.image (fun i => g.index (p i))).card : ℝ) ≤ 1600 * (1+g.R/g.δ)^2 := by
  let m := ⌊40 * (g.R / g.δ)⌋₊ + 1
  have hs : A.image (fun i => g.index (p i)) ⊆ range m ×ˢ range m := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact mem_product.mpr ⟨mem_range.mpr (g.slot_bound ((Complex.abs_re_le_norm _).trans (h i hi))),
      mem_range.mpr (g.slot_bound ((Complex.abs_im_le_norm _).trans (h i hi)))⟩
  have hc := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hs)
  rw [card_product,card_range,Nat.cast_mul,← sq] at hc
  have hR : 0 ≤ g.R := by linarith only [g.room,g.X_pos,g.d_pos]
  have hr := div_nonneg hR g.positive.le
  have hm : (m : ℝ) ≤ 40*(1 + g.R/g.δ) := by
    unfold m
    push_cast
    linarith only [Nat.floor_le (show 0 ≤ 40*(g.R/g.δ) by positivity)]
  refine hc.trans ?_
  rw [show (1600 : ℝ) = 40^2 by norm_num, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hm _

theorem disk_cover (h : ∀ i ∈ A, ‖p i‖ ≤ 2*g.R) :
    ∃ J : Finset (ℂ × ℝ), (J.card : ℝ) ≤ 1600 * (1+g.R/g.δ)^2 ∧
      (∀ z ∈ J, z.2 = g.δ/5 ∧ ∃ i ∈ A, ‖p i - z.1‖ ≤ z.2) ∧
      ∀ i ∈ A, ∃ z ∈ J, ‖p i - z.1‖ ≤ z.2 := by
  classical
  let F := A.image (fun i => g.index (p i))
  let J := F.image (fun k => (g.point k,g.δ/5))
  refine ⟨J,(Nat.cast_le.mpr card_image_le).trans (g.cell_count p A h),?_,?_⟩
  · intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact ⟨rfl,i,hi,g.snapped (h i hi)⟩
  · intro i hi
    exact ⟨_,mem_image_of_mem _ (mem_image_of_mem _ hi),g.snapped (h i hi)⟩

end UniqueCFT.Geometry.Crown.Layout
end
