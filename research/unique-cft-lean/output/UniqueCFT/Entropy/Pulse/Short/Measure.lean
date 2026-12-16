module

public import UniqueCFT.Geometry.Pulse.Short.Flat
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrated displacements of the selected short side, of the
endpoint bands and of the initial endpoint cutoff. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Short

open Geometry.Pulse Geometry.Pulse.Short Set MeasureTheory

variable {a L ε m δ M U D : ℝ} {g f : ℝ → ℝ}

private theorem two_intervals (v : Shift L) (hM : 0 ≤ M) (hw : 0 ≤ U)
    (hv : ∀ x, v.val x ≤ M) {y z : ℝ}
    (hs : ∀ x, v.val x ≠ 0 → x ∈ Icc y (y+U) ∪ Icc z (z+U)) :
    (∫ x, v.val x) ≤ 2*U*M := by
  let b (y : ℝ) := (Icc y (y+U)).indicator (fun _ => M)
  have hb (w : ℝ) : Integrable (b w) :=
    (integrableOn_const (C := M) (by simp : volume (Icc w (w+U)) ≠ ⊤)).integrable_indicator
      measurableSet_Icc
  have hp (w x : ℝ) : 0 ≤ b w x := indicator_nonneg (fun _ _ => hM) _
  have hm (w : ℝ) : (∫ x, b w x) = U*M := by
    unfold b
    rw [integral_indicator_const _ measurableSet_Icc,
      Real.volume_real_Icc,add_sub_cancel_left,max_eq_left hw,smul_eq_mul]
  have he (x : ℝ) : v.val x ≤ b y x + b z x := by
    by_cases hx : v.val x = 0
    · rw [hx]
      exact add_nonneg (hp _ _) (hp _ _)
    rcases hs x hx with hh | hh
    · exact (hv x).trans ((show b y x = M from indicator_of_mem hh _).symm.trans_le
        (le_add_of_nonneg_right (hp _ _)))
    · exact (hv x).trans ((show b z x = M from indicator_of_mem hh _).symm.trans_le
        (le_add_of_nonneg_left (hp _ _)))
  refine (integral_mono (v.continuous.integrable_of_hasCompactSupport v.compact)
    ((hb y).add (hb z)) he).trans_eq ?_
  rw [integral_add' (hb y) (hb z),hm,hm]
  ring

private theorem near_ends (v : Shift L) (hM : 0 ≤ M) (hw : 0 ≤ D)
    (hv : ∀ x, v.val x ≤ M) (hs : ∀ x, v.val x ≠ 0 → depth L x ≤ D) :
    (∫ x, v.val x) ≤ 2*D*M := by
  apply two_intervals v hM hw hv (y := 0) (z := L-D)
  intro x hx
  have hu : x ∈ Ioo 0 L := by_contra fun h => hx (v.out _ h)
  rcases min_le_iff.mp (hs x hx) with h | h
  · exact Or.inl ⟨hu.1.le,by simpa using h⟩
  · exact Or.inr ⟨by linarith only [h],by linarith only [hu.2]⟩

variable (e : Track a L ε m g) (b : Gauge a ε)

theorem band_integral (hf : UnitSlope f) (hm : 0 ≤ M) (hu : 0 ≤ U)
    (h : Narrow e f U) :
    (∫ x, (e.shift b hf hm).val x) ≤ 2*(U+32*b.reach)*M := by
  have hp := b.positive
  obtain ⟨y,z,he⟩ := h b.reach hp
  apply two_intervals _ hm (by positivity) (fun _ => gate.le hp hm _) (y := y) (z := z)
  intro x hx
  obtain ⟨hd,hg⟩ := e.band_inside b hf hm hx
  have hh := le_depth.mp hd.le
  have ha := he (e.coord.symm x) (by linarith only [hp,hh.1])
    (by linarith only [hp,hh.2]) hg.le
  rwa [OrderIso.apply_symm_apply] at ha

theorem late_integral (hm : 0 ≤ M) :
    (∫ x, (e.shift b (edge_slope L b.reach) hm).val x) ≤ 2*(48*b.reach)*M := by
  have hp := b.positive
  apply near_ends _ hm (by positivity) (fun _ => gate.le hp hm _)
  intro x hx
  obtain ⟨hd,hg⟩ := e.band_inside b (edge_slope L b.reach) hm hx
  have hv := e.depth_lower (le_trans (by positivity) hd.le)
  have ht := e.depth_upper (le_trans (mul_nonneg b.fraction.le (le_trans (by positivity) hd.le)) hv)
  rw [OrderIso.apply_symm_apply] at ht
  unfold edge at hg
  linarith only [ht,hg]

theorem end_integral (hd : 0 < δ) (hD : 0 < D) (hm : 0 ≤ M) :
    (∫ x, (endShift L D hd hm).val x) ≤ 2*(24*D)*M :=
  near_ends _ hm (by positivity) (fun _ => gate.le hd hm _) fun _ h => (end_inside hd hm h).2.le

theorem band_off (hf : UnitSlope f) (hm : 0 ≤ M) (h : L < b.reach) :
    (∫ x, (e.shift b hf hm).val x) = 0 := by
  have he : (e.shift b hf hm).val = 0 := by
    funext x
    apply e.band_zero b hf hm
    have hu := le_depth.mp (le_refl (depth L (e.coord.symm x)))
    linarith only [h,hu.1,hu.2,b.positive]
  simp [he]

end UniqueCFT.Entropy.Pulse.Short
end
