module

public import UniqueCFT.Lattice.Report.Restart.Signal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Mean-square estimates on the original critical spin law, uniform
over both instruments and all fine scales. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open MeasureTheory Mixing QFTModel.Ising3D Response Response.Block Filter
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {D B ε : ℝ} {W V : Allowed P s}

theorem card_index (n : ℕ) : (Fintype.card (Index n) : ℝ) = (n:ℝ)^3 := by
  rw [Fintype.card_coe,cell_card,Nat.cast_pow]

def gap (W V : Allowed P s) (n : ℕ) (σ : SpinConfiguration) (i : Index n) :=
  (laws W n σ i).mean P.menu.mark - (laws V n σ i).mean P.menu.mark

theorem gap_eq (W V : Allowed P s) (n : ℕ) (σ : SpinConfiguration) (i : Index n) :
    gap W V n σ i = shiftReading (s • i.val) (mark W - mark V) σ := by
  rw [gap,laws,laws,W.reportAt.stationary,V.reportAt.stationary]
  rfl

theorem gap_local (W V : Allowed P s) (n : ℕ) (i : Index n) :
    SpinLocal (ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid.translate (s • i.val) (box s))
      (fun σ => gap W V n σ i) := by
  simp_rw [gap_eq]
  exact (diff_local W V).shift _

theorem Close.gap_square (h : Close W V D) (n : ℕ) (i : Index n) :
    (∫ σ, gap W V n σ i ^ 2 ∂ν.val.toMeasure) ≤ D^2 := by
  simp_rw [gap_eq]
  exact ((diff_local W V).square.integral_translate ν (s • i.val)).trans_le h

theorem Close.gap_abs (h : Close W V D) (hd : 0 < D) (n : ℕ) (i : Index n) :
    (∫ σ, |gap W V n σ i| ∂ν.val.toMeasure) ≤ D :=
  Observation.integral_abs_le_of_sq ((gap_local W V n i).memLp_two ν.val) hd.le (h.gap_square n i)

theorem Close.total_square (h : Close W V D) (n : ℕ) :
    (∫ σ, ∑ i, gap W V n σ i ^ 2 ∂ν.val.toMeasure) ≤ (n:ℝ)^3 * D^2 := by
  rw [integral_finsetSum _ (fun i _ => (gap_local W V n i).square.integrable ν.val)]
  apply (Finset.sum_le_sum fun i _ => h.gap_square n i).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_index]

theorem Close.total_abs (h : Close W V D) (hd : 0 < D) (n : ℕ) :
    (∫ σ, ∑ i, |gap W V n σ i| ∂ν.val.toMeasure) ≤ (n:ℝ)^3 * D := by
  rw [integral_finsetSum _ (fun i _ => (gap_local W V n i).abs.integrable ν.val)]
  apply (Finset.sum_le_sum fun i _ => h.gap_abs hd n i).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_index]

structure FactorControl (P : Protocol ν p) (n : ℕ) (B : ℝ) : Prop where
  pos : 0 < B
  width : 0 < n
  bound : ∀ {s} (W : Allowed P s), |factor W n| ≤ B / (n:ℝ)^2
  change : ∀ {s} {W V : Allowed P s} {D : ℝ}, Close W V D → 0 < D →
    |factor W n - factor V n| ≤ B / (n:ℝ)^2 * D

theorem eventually_factor (P : Protocol ν p) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, FactorControl P n B := by
  obtain ⟨c,C,hc,hC,h⟩ := P.reference_bounds
  let B := C + C*(P.K/P.menu.low)
  have hk := P.magnetic.positive
  have hm := P.menu.nonzero
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B,hB,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with n hu hn
  refine ⟨hB,hn,?_,?_⟩
  · intro s W
    rw [factor,abs_of_pos (div_pos (hc.trans_le (hu s W).1) (by positivity))]
    apply (div_le_div_of_nonneg_right (hu s W).2 (by positivity : 0 ≤ (n:ℝ)^3)).trans
    rw [show C * (n:ℝ) / (n:ℝ)^3 = C / (n:ℝ)^2 by field_simp]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
  intro s W V D hw hd
  have he := hw.reference_dist hd (hc.trans_le (hu s V).1) (hu s V).2
  rw [factor,factor,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)^3)]
  apply (div_le_div_of_nonneg_right he (by positivity : 0 ≤ (n:ℝ)^3)).trans
  rw [show (C * (n:ℝ) * (P.K/P.menu.low) * D) / (n:ℝ)^3 =
      C*(P.K/P.menu.low) / (n:ℝ)^2 * D by field_simp]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (le_add_of_nonneg_left hC.le) (sq_nonneg _)) hd.le

theorem eventually_signal (P : Protocol ν p) (f : RealTest) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {s : ℕ} {W V : Allowed P s} {D : ℝ}, Close W V D → 0 < D →
      (∫ σ, (signal W n f σ - signal V n f σ)^2 ∂ν.val.toMeasure) ≤ ε * D^2 := by
  obtain ⟨Q⟩ := parameter P.magnetic
  obtain ⟨A,hA,hu⟩ := unit_bound ν p
  let B := A / P.menu.low^4 * (27 * Q.rowConstant * (supBound f)^2 * (2*P.K)^2)
  have ht : Tendsto (fun n : ℕ => B * (n:ℝ)^(-Q.exponent)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using
      ((tendsto_rpow_neg_atTop Q.exponent_pos).comp tendsto_natCast_atTop_atTop).const_mul B
  filter_upwards [ht.eventually_le_const he,hu,eventually_gt_atTop 0] with n hn hv hn'
  intro s W V D h hd
  obtain ⟨hp,hq⟩ := hv s W.pos
  exact (h.signal_square hd Q hn' f hp hA hq).trans
    (mul_le_mul_of_nonneg_right hn (sq_nonneg D))

end UniqueCFT.Report.Restart
end
