module

public import UniqueCFT.Conformal.Domain.Aperture
public import UniqueCFT.Conformal.Domain.Trace
public import UniqueCFT.Conformal.Domain.Triple
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! A real-axis geometric series need not be uniformly bounded termwise
in the whole upper half-plane. A controlled exponential growth in the
index still gives local uniform summability, by widening the real interval
used in the two-constants estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Set Filter Complex Metric
open scoped Topology Real

private theorem exp_factor (n k : ℕ) (C : ℝ) :
    C * 256^n * Real.exp (-((n : ℝ) * ((k : ℝ) * Real.log 2))) =
      C * (256 / (2 : ℝ)^k)^n := by
  rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_natCast_mul, Real.exp_log (by norm_num),
    div_pow, div_eq_mul_inv, mul_assoc]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Global size of a cutoff difference and improved decay on a real interval. -/
theorem transfer_geometric {F : ℂ → E} {n : ℕ} {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hg : UpperBound F (C * 256^n))
    (hl : ∀ t ∈ Ioo (-R) R, ‖F t‖ ≤ C * (1/4 : ℝ)^n)
    {z : ℂ} (hz : 0 ≤ z.im) (hr : |z.re| < R)
    (ha : (toHalf (-R) R z).arg < π / 20) :
    ‖F z‖ ≤ C * (1/2 : ℝ)^n := by
  rcases hz.eq_or_lt with he | hp
  · have h := hl z.re (abs_lt.mp hr)
    rw [show (z.re : ℂ) = z from Complex.ext rfl (by simp [he])] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by norm_num) (by norm_num : (1/4 : ℝ) ≤ 1/2) n) hC)
  let L := (n : ℝ) * (10 * Real.log 2)
  have hL : 0 ≤ L := by unfold L; positivity
  have hh (t : ℝ) (ht : t ∈ Ioo (-R) R) :
      ‖F t‖ ≤ C * 256^n * Real.exp (-L) := by
    have he := exp_factor n 10 C
    norm_num at he
    exact (hl t ht).trans_eq he.symm
  have ht := halfPlane_angle_decay hg.hol hg.cont hg.bound hh hL (by linarith) hp
  refine ht.trans ((mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (large_interval_gain hR hp ha) hL))) (by positivity)).trans_eq ?_)
  rw [show L * (9/10) = (n : ℝ) * (9 * Real.log 2) by unfold L; ring]
  have he := exp_factor n 9 C
  norm_num at he
  exact he

/-- The real-axis hypothesis is local. The constant may depend on
the interval but must be uniform in the index. -/
structure GeometricSeries (F : ℕ → ℂ → E) : Prop where
  growth : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, UpperBound (F n) (B * 256^n)
  axis : ∀ R : ℝ, 0 < R → ∃ A : ℝ, ∀ n : ℕ, ∀ t ∈ Ioo (-R) R, ‖F n t‖ ≤ A * (1/4 : ℝ)^n

namespace GeometricSeries

variable {F : ℕ → ℂ → E} (h : GeometricSeries F)

include h in
theorem local_bound (z : ℂ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n : ℕ, ∀ w ∈ ball z 1, 0 ≤ w.im → ‖F n w‖ ≤ u n := by
  obtain ⟨R, hR, hw⟩ := exists_large_interval z
  obtain ⟨A, ha⟩ := h.axis R hR
  obtain ⟨B, hB, hb⟩ := h.growth
  refine ⟨fun n => max A B * (1/2 : ℝ)^n,
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_left _, ?_⟩
  intro n w hm him
  obtain ⟨hr, ht⟩ := hw w hm
  exact transfer_geometric (hB.trans (le_max_right _ _)) hR
    (F := F n) ⟨(hb n).hol, (hb n).cont, fun v hv =>
      ((hb n).bound v hv).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
    (fun t h' => (ha n t h').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) him hr ht

variable [CompleteSpace E]

include h in
theorem summable (t : ℝ) : Summable (fun n => F n t) := by
  obtain ⟨u, hu, hb⟩ := h.local_bound t
  exact hu.of_norm_bounded fun n => hb n t (mem_ball_self one_pos) (by simp)

include h in
theorem trace : UpperTrace (fun t : ℝ => ∑' n, F n t) := by
  obtain ⟨B, _, hb⟩ := h.growth
  refine ⟨fun z => ∑' n, F n z, ?_, ?_, fun _ => rfl⟩
  · intro z hz
    obtain ⟨u, hu, hbound⟩ := h.local_bound z
    let V := EOW.UpperHalfPlane ∩ ball z 1
    have hv : IsOpen V := EOW.upperHalfPlane_isOpen.inter isOpen_ball
    have hd := Complex.differentiableOn_tsum_of_summable_norm hu
      (F := F) (fun n => (hb n).hol.mono inter_subset_left) hv
      (fun n w hw => hbound n w hw.2 (show 0 < w.im from hw.1).le)
    exact (hd.differentiableAt (hv.mem_nhds ⟨hz, mem_ball_self one_pos⟩)).differentiableWithinAt
  · intro z hz
    obtain ⟨u, hu, hbound⟩ := h.local_bound z
    have hc : ContinuousOn (fun w => ∑' n, F n w) ({w : ℂ | 0 ≤ w.im} ∩ ball z 1) :=
      continuousOn_tsum (fun n => (hb n).cont.mono inter_subset_left) hu
        (fun n w hw => hbound n w hw.2 hw.1)
    exact (hc z ⟨hz, mem_ball_self one_pos⟩).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ (ball_mem_nhds _ one_pos))

end GeometricSeries
end UniqueCFT.Diamond.Domain
end
