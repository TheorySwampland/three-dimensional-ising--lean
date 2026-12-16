module

public import UniqueCFT.Selection.Loop.Support
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A physical pair of labels and a variable sweep length. The length
absorbs both the label density and the circumference of the loop. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Real Set Filter
open scoped Topology NNReal

namespace Loop

def single (φ : ℝ → ℝ) (c x : ℝ) := if 0 < x then φ (log x - c) / x else 0

theorem single_smooth {φ : ℝ → ℝ} (h : TimeTest φ) (c : ℝ) : ContDiff ℝ 2 (single φ c) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : 0 < x
  · have hd : ContDiffAt ℝ 2 (fun y => φ (log y - c) / y) x := by
      have hl : ContDiffAt ℝ 2 log x := contDiffAt_id.log hx.ne'
      exact (h.smooth.contDiffAt.comp x (hl.sub contDiffAt_const)).div contDiffAt_id hx.ne'
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    exact ite_eq_left hy
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ((le_of_not_gt hx).trans_lt (exp_pos (c-1)))] with y hy
    by_cases h' : 0 < y
    · have hy' : log y < c - 1 := (log_lt_iff_lt_exp h').mpr hy
      have h'' : 1 ≤ |log y - c| := (by linarith : 1 ≤ -(log y - c)).trans (neg_le_abs _)
      simp [single,h',(h.zero _ h'').1]
    · exact ite_eq_right h'

theorem single_nonneg {φ : ℝ → ℝ} (hn : ∀ u, 0 ≤ φ u) (c x : ℝ) : 0 ≤ single φ c x := by
  unfold single
  split
  · exact div_nonneg (hn _) (by positivity)
  · exact le_rfl

def contacts : Set (ℝ × ℝ) := Icc (23/8,7/8) (25/8,9/8)

theorem contacts_compact : IsCompact contacts := isCompact_Icc

theorem contacts_radii {z : ℝ × ℝ} (hz : z ∈ contacts) :
    z.2 ∈ Icc (7/8) (9/8) ∧ (z.1-z.2)/2 ∈ Icc (7/8) (9/8) := by
  change ((23:ℝ)/8 ≤ z.1 ∧ 7/8 ≤ z.2) ∧ (z.1 ≤ 25/8 ∧ z.2 ≤ 9/8) at hz
  exact ⟨⟨hz.1.2,hz.2.2⟩,by constructor <;> linarith [hz.1.1,hz.1.2,hz.2.1,hz.2.2]⟩

end Loop

namespace AngularProbe

open Loop

variable {P : AngularProfile} {Ω : Type*} [MeasurableSpace Ω]

def pairDensity (Q : AngularProbe P Ω) (z : ℝ × ℝ) :=
  single Q.φ (log 3) z.1 * single Q.φ 0 z.2

def weight (Q : AngularProbe P Ω) (z : ℝ × ℝ) := 16 * ((z.1+z.2)/2) * Q.pairDensity z

theorem pairDensity_nonneg (Q : AngularProbe P Ω) (z : ℝ × ℝ) : 0 ≤ Q.pairDensity z :=
  mul_nonneg (single_nonneg Q.physical.time_nonneg _ _) (single_nonneg Q.physical.time_nonneg _ _)

theorem pairDensity_smooth (Q : AngularProbe P Ω) : ContDiff ℝ 2 Q.pairDensity :=
  ((single_smooth Q.physical.time _).comp contDiff_fst).mul
    ((single_smooth Q.physical.time _).comp contDiff_snd)

theorem weight_smooth (Q : AngularProbe P Ω) : ContDiff ℝ 2 Q.weight := by
  have := Q.pairDensity_smooth
  unfold weight
  fun_prop

variable {Q : AngularProbe P Ω}

theorem Centered.single_bound (h : Q.Centered) {c x : ℝ} (hx : single Q.φ c x ≠ 0) :
    x ∈ Icc (exp c * (23/24)) (exp c * (25/24)) := by
  by_cases hp : 0 < x
  · rw [single, ite_eq_left hp] at hx
    rw [div_eq_mul_inv] at hx
    have ht := h.unit _ (left_ne_zero_of_mul hx)
    have he : exp c * exp (log x - c) = x := by rw [← exp_add, add_sub_cancel, exp_log hp]
    exact ⟨(mul_le_mul_of_nonneg_left ht.1 (exp_pos c).le).trans_eq he,
      he.symm.trans_le (mul_le_mul_of_nonneg_left ht.2 (exp_pos c).le)⟩
  · exact False.elim (hx (ite_eq_right hp))

theorem Centered.pairDensity_mem (h : Q.Centered) {z : ℝ × ℝ} (hz : Q.pairDensity z ≠ 0) :
    z ∈ contacts := by
  have hx := h.single_bound (left_ne_zero_of_mul hz)
  have hy := h.single_bound (right_ne_zero_of_mul hz)
  norm_num [exp_log] at hx hy
  exact ⟨⟨hx.1,le_trans (by norm_num) hy.1⟩,hx.2,le_trans hy.2 (by norm_num)⟩

theorem Centered.weight_mem (h : Q.Centered) {z : ℝ × ℝ} (hz : Q.weight z ≠ 0) :
    z ∈ contacts := h.pairDensity_mem (right_ne_zero_of_mul hz)

theorem Centered.weight_nonneg (h : Q.Centered) (z : ℝ × ℝ) : 0 ≤ Q.weight z := by
  by_cases hw : Q.weight z = 0
  · exact hw.ge
  have hz := h.weight_mem hw
  have hx : (23:ℝ)/8 ≤ z.1 := hz.1.1
  have hy : (7:ℝ)/8 ≤ z.2 := hz.1.2
  exact mul_nonneg (by linarith) (Q.pairDensity_nonneg z)

theorem Centered.weight_compact (h : Q.Centered) : HasCompactSupport Q.weight :=
  HasCompactSupport.of_support_subset_isCompact contacts_compact fun _ hz => h.weight_mem hz

theorem Centered.weight_lipschitz (h : Q.Centered) : ∃ L : ℝ≥0, LipschitzWith L Q.weight :=
  ContDiff.lipschitzWith_of_hasCompactSupport h.weight_compact Q.weight_smooth (by norm_num)

theorem Centered.weight_bounded (h : Q.Centered) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, Q.weight z ≤ C := by
  obtain ⟨C,hC⟩ := h.weight_compact.exists_bound_of_continuous Q.weight_smooth.continuous
  exact ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), fun z =>
    (le_abs_self _).trans ((hC z).trans (le_max_left _ _))⟩

end AngularProbe
end UniqueCFT.Selection
end
