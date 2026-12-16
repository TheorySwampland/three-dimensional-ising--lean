module

public import UniqueCFT.Entropy.Loop.Corner.Strip
public import UniqueCFT.Entropy.Repair.Tie
import Mathlib.Tactic.Linarith

/-! Truncation of the circular shoulder by a vertical continuation.
The no-tie statement includes the straight sloping profile of radius zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open Set Real MeasureTheory

variable {s β T : ℝ}

def cap (s β T y : ℝ) := abscissa s β (min y T)

theorem measurable_cap (s β T : ℝ) : Measurable (cap s β T) :=
  measurable_abscissa measurable_const measurable_const (measurable_id'.min measurable_const)

theorem cap_bounded (s β T : ℝ) : ∃ B, ∀ y ∈ Ioo 0 (2*T), |cap s β T y| ≤ B := by
  let u := tan (β / 2)
  let A := fun x : ℝ => max |√(x*(2*s-x))| |tangent (2*s-x) u x|
  have hm : Continuous A := by unfold A tangent; fun_prop
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hm.continuousOn (K := Icc (0:ℝ) T)
  refine ⟨B,fun y hy => ?_⟩
  have hx : min y T ∈ Icc 0 T :=
    ⟨le_min hy.1.le (by linarith only [hy.1,hy.2]),min_le_right _ _⟩
  refine le_trans (b := A (min y T)) ?_ (hB (mem_image_of_mem _ hx))
  unfold A cap abscissa reach
  split
  · exact le_max_left _ _
  exact le_max_right _ _

private theorem avoid_left (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) {z : ℂ} (hz : z.im ≠ -s) :
    ∀ᵐ a ∂orientation, ∀ i : Site, i ≠ 0 →
      let w := z + rotation a (embed i)
      0 < -w.im → w.re ≠ -abscissa s β (-w.im) := by
  have hp : β < π := by linarith only [hb.2,pi_pos]
  rcases hs.eq_or_lt with rfl|hs
  · let u := tan (β/2)
    have hu : 0 < u := tan_pos_of_pos_of_lt_pi_div_two (half_pos hb.1) (by linarith)
    filter_upwards [ae_avoid_line z (2*u) (u^2-1) 0 (.inl (mul_pos two_pos hu).ne')]
      with a ha i hi
    intro w hw he
    have hn : ¬ -w.im ≤ (2*0 - -w.im)*u^2 :=
      not_le.mpr ((mul_nonpos_of_nonpos_of_nonneg (by linarith only [hw])
        (sq_nonneg _)).trans_lt hw)
    change w.re = -reach 0 u (-w.im) at he
    rw [reach,ite_eq_right hn,tangent,← neg_eq_iff_eq_neg,eq_div_iff (mul_pos two_pos hu).ne'] at he
    apply ha i hi
    change 2*u*w.re + (u^2-1)*w.im = 0
    linarith only [he]
  have hz' : z.im ≠ (-1)*s := by simpa only [neg_one_mul]
  filter_upwards [ae_avoid_edge hs hb.1 hp (Or.inr rfl) hz'] with a ha i hi
  intro w hw he
  apply ha i hi (by rw [neg_one_mul]; exact hw)
  rw [neg_one_mul,neg_one_mul]
  exact neg_eq_iff_eq_neg.mpr he

theorem cap_untied (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) (T : ℝ) :
    UntiedFront (2*T) (cap s β T) := by
  filter_upwards [ae_restrict_of_ae (volume.ae_ne s)] with y hy
  let z := Complex.mk (-cap s β T y) (-y)
  have hz : z.im ≠ -s := fun h => hy (neg_injective h)
  filter_upwards [avoid_left hs hb hz,
    ae_avoid_line z 1 0 (-abscissa s β T) (.inl one_ne_zero)] with a ha hh i hi
  intro w hw he
  unfold cap at he
  rcases le_total (-w.im) T with ht|ht
  · rw [min_eq_left ht] at he
    exact ha i hi hw.1 he
  rw [min_eq_right ht] at he
  exact hh i hi (by rw [one_mul,zero_mul,add_zero]; exact he)

def reading (S : Finset Site → ℝ) (s β T y : ℝ) :=
  Inner.Polygon.rootCost S (front (2*T) (cap s β T)) (Complex.mk (-cap s β T y) (-y))

theorem measurable_reading (S : Finset Site → ℝ) (s β T : ℝ) :
    Measurable (reading S s β T) :=
  measurable_front_cost S _ (measurable_cap s β T)

theorem integrable_reading {S : Finset Site → ℝ} {M : ℝ}
    (hm : SiteBound S M) (s β T : ℝ) : IntegrableOn (reading S s β T) (Ioo 0 (2*T)) :=
  integrable_front hm _ (measurable_cap s β T)

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
