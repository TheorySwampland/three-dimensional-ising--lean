module

public import UniqueCFT.Entropy.Half.Region
public import UniqueCFT.Entropy.Loop.ForceHalfDisk
public import UniqueCFT.Entropy.Loop.ForceFinite
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two enlarged histories used at a probe site. The backward
history and its half-turn are disjoint away from the sweeping line.
The forward history fits in a half disk centered at the probe. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Half

open Set Sweep Sweep.TwoSided MeasureTheory Metric Filter
open scoped ComplexConjugate

/-- The arrival parameter of a point in the sector. -/
def slope (z : ℂ) := z.im / z.re

def side (z w : ℂ) := (conj z * w).im

def past (L : ℝ) (z : ℂ) := ball z (20 * L) ∩ {w | side z w ≤ 0}

def future (L : ℝ) (z : ℂ) :=
  chamber L ∩ ((square L)ᶜ ∪ {w | 0 ≤ side z w})

variable {L : ℝ} {z w : ℂ}

theorem side_eq (z w : ℂ) : side z w = z.re * w.im - z.im * w.re := by
  simp [side,sub_eq_add_neg]

theorem side_rotate (z u : ℂ) :
    side z (z + rotation (direction z) u) = ‖z‖ * u.im := by
  let b := direction z
  have hn : (‖z‖ : ℂ) * (b : ℂ) = z := norm_mul_direction _
  have hb : conj (b : ℂ) * (b : ℂ) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
    norm_num
  have hc : conj z = (‖z‖ : ℂ) * conj (b : ℂ) := by
    have he := congrArg (fun v : ℂ => conj v) hn
    rw [map_mul, Complex.conj_ofReal] at he
    exact he.symm
  have ht : conj z * rotation b u = (‖z‖ : ℂ) * u := by
    rw [hc,rotation_apply,mul_assoc,← mul_assoc (conj (b : ℂ)),hb,one_mul]
  rw [side, mul_add, ht, mul_comm (conj z) z, Complex.mul_conj]
  simp

theorem window_past (L : ℝ) (z : ℂ) : Window (past L z) := by
  have hm : Measurable (side z) :=
    Complex.measurable_im.comp (measurable_const.mul measurable_id')
  exact ⟨measurableSet_ball.inter (measurableSet_le hm measurable_const),
    isBounded_ball.subset inter_subset_left⟩

theorem window_future (L : ℝ) (z : ℂ) : Window (future L z) := by
  have hm : Measurable (side z) :=
    Complex.measurable_im.comp (measurable_const.mul measurable_id')
  exact ⟨(window_chamber L).measurable.inter
    ((window_square L).measurable.compl.union (measurableSet_le measurable_const hm)),
    (window_chamber L).bounded.subset inter_subset_left⟩

theorem side_of_slope (hz : z ∈ square L) (hw : w ∈ square L) :
    slope w ≤ slope z ↔ side z w ≤ 0 := by
  rw [slope, slope, div_le_div_iff₀ hw.1 hz.1, side_eq]
  constructor <;> intro <;> linarith

theorem past_mem (hz : z ∈ sector L) (hw : w ∈ square L)
    (he : w ∈ sector L → slope w ≤ slope z) : w ∈ past L z := by
  have h₁ := norm_chamber (square_chamber L hz.1)
  have h₂ := norm_chamber (square_chamber L hw)
  refine ⟨mem_ball.mpr ?_, (side_of_slope hz.1 hw).mp ?_⟩
  · rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  by_cases h : w ∈ sector L
  · exact he h
  have hw' : w.re ≤ depth w := le_of_not_gt fun h' => h ⟨hw,h'⟩
  have hz' : depth z < z.re := hz.2
  apply le_trans (b := -1)
  · rw [slope, div_le_iff₀ hw.1]
    unfold depth at hw'
    linarith
  · rw [slope, le_div_iff₀ hz.1.1]
    unfold depth at hz'
    linarith

theorem future_mem (hz : z ∈ sector L) (hw : w ∈ chamber L)
    (he : w ∈ square L → slope z ≤ slope w) : w ∈ future L z := by
  refine ⟨hw,or_iff_not_imp_left.mpr fun h => ?_⟩
  have hw' : w ∈ square L := not_not.mp h
  have hu := (side_of_slope hw' hz.1).mp (he hw')
  change 0 ≤ side z w
  rw [side_eq] at hu ⊢
  linarith

theorem future_side (hz : z ∈ probe L) (hw : w ∈ future L z)
    (hu : z + z - w ∈ chamber L) : 0 ≤ side z w := by
  rcases hw with ⟨hw,he | he⟩
  · obtain ⟨ha,hb,hc,hd⟩ := hw
    obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := hz
    have hu₁ := hu.1
    have hu₂ := hu.2.2.1
    rw [Complex.sub_re,Complex.add_re] at hu₁
    simp only [depth,Complex.sub_im,Complex.add_im] at hu₂
    have hw' : depth w ≤ 0 := by
      by_contra! hg
      have hl : depth w < 4 * L := by unfold depth at *; linarith
      exact he ⟨ha,by linarith,hg,hl⟩
    rw [side_eq]
    have h₁ : 0 ≤ w.im := by unfold depth at hw'; linarith
    have h₂ : z.im ≤ 0 := by unfold depth at hy; linarith
    exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg h₂ ha.le).trans
      (mul_nonneg (by linarith) h₁))
  · exact he

end UniqueCFT.Entropy.Half
end
