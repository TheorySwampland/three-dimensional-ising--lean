module

public import StressTensor.IsingIII.Generation.Multiplier.Record
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A vector supported on a closed interval admits every power of the
centered multiplier. Graph commutation transfers the power bounds to its
image, forcing the image to have the same support constraint. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Multiplier

open MeasureTheory Filter Set UniqueCFT.Entropy.Planar
open scoped Topology

variable {α : Type*} {m : MeasurableSpace α} [m₀ : MeasurableSpace α] {μ : Measure α}
    [Fact (m ≤ m₀)] {P : Space m μ →L[ℂ] Space m μ} {q : α → ℝ} {R t : ℝ}

theorem Graph.powers (gq : Graph P q) (hq : Measurable[m] q) (hR : 0 ≤ R)
    {x : Space m μ} (hx : ∀ᵐ w ∂μ, R < |q w| → x.val w = 0) (n : ℕ) :
    ∃ y : Space m μ, ‖y‖ ≤ R ^ n * ‖x‖ ∧
      y.val =ᵐ[μ] (fun w => q w ^ n • x.val w) ∧
      (P y).val =ᵐ[μ] (fun w => q w ^ n • (P x).val w) := by
  let s := {w | |q w| ≤ R}
  have hs : MeasurableSet[m] s :=
    measurableSet_le (continuous_abs.measurable.comp hq) measurable_const
  have hb (w : α) : |s.indicator q w| ≤ R := by
    by_cases hw : w ∈ s
    · rw [indicator_of_mem hw]
      exact hw
    · rw [indicator_of_notMem hw, abs_zero]
      exact hR
  have hf : RecordBound μ m (s.indicator q) :=
    ⟨(hq.indicator hs).stronglyMeasurable.aestronglyMeasurable, R, ae_of_all _ hb⟩
  have hn (v : Space m μ) : ‖hf.op v‖ ≤ R * ‖v‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul (f := (hf.op v).val) (g := v.val)
    filter_upwards [hf.op_smul v] with w hw
    rw [hw, Pi.smul_apply', norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb w) (norm_nonneg _)
  induction n with
  | zero =>
    simp only [pow_zero, one_mul, one_smul]
    exact ⟨x,le_rfl,EventuallyEq.rfl,EventuallyEq.rfl⟩
  | succ n ih =>
    obtain ⟨y,hy,he,hp⟩ := ih
    have hu : (hf.op y).val =ᵐ[μ] fun w => q w • y.val w := by
      filter_upwards [hf.op_smul y, he, hx] with w hw h₁ h₂
      rw [hw, Pi.smul_apply']
      by_cases h : w ∈ s
      · rw [indicator_of_mem h]
      · have hl : R < |q w| := lt_of_not_ge h
        rw [h₁, h₂ hl, smul_zero, smul_zero, smul_zero]
    refine ⟨hf.op y, ?_, ?_, ?_⟩
    · rw [pow_succ', mul_assoc]
      exact (hn y).trans (mul_le_mul_of_nonneg_left hy hR)
    · filter_upwards [hu, he] with w hw hew
      rw [hw, hew, pow_succ', mul_smul]
    · filter_upwards [gq y (hf.op y) hu, hp] with w hw hpw
      rw [hw, hpw, pow_succ', mul_smul]

theorem Graph.outside (gq : Graph P q) (hq : Measurable[m] q) (hR : 0 ≤ R) (hrt : R < t)
    {x : Space m μ} (hx : ∀ᵐ w ∂μ, R < |q w| → x.val w = 0) :
    ∀ᵐ w ∂μ, t ≤ |q w| → (P x).val w = 0 := by
  have ht := hR.trans_lt hrt
  have hs : MeasurableSet[m] {w | t ≤ |q w|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp hq)
  let T := (RecordBound.indicator_one (μ := μ) hs).op
  apply (indicator_zero hs (P x)).mp
  apply norm_eq_zero.mp
  have hl : Tendsto (fun n : ℕ => (R / t) ^ n * (‖P‖ * ‖x‖)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg hR ht.le) ((div_lt_one ht).mpr hrt)).mul_const (‖P‖ * ‖x‖)
  refine le_antisymm (ge_of_tendsto' hl fun n => ?_) (norm_nonneg _)
  obtain ⟨y,hy,_,he⟩ := gq.powers hq hR hx n
  calc
    ‖T (P x)‖ ≤ (t ^ n)⁻¹ * ‖P y‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul (f := (T (P x)).val) (g := (P y).val)
      filter_upwards [indicator_ae hs (P x), he] with w hw hw'
      change (T (P x)).val w = _ at hw
      rw [hw]
      by_cases h : w ∈ {w | t ≤ |q w|}
      · rw [indicator_of_mem h, hw', norm_smul, Real.norm_eq_abs, abs_pow]
        calc
          _ = (t ^ n)⁻¹ * (t ^ n * ‖(P x).val w‖) :=
            (inv_mul_cancel_left₀ (pow_pos ht n).ne' _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le h n) (norm_nonneg _))
            (inv_nonneg.mpr (pow_pos ht n).le)
      · rw [indicator_of_notMem h, norm_zero]
        exact mul_nonneg (inv_nonneg.mpr (pow_pos ht n).le) (norm_nonneg _)
    _ ≤ (t ^ n)⁻¹ * (‖P‖ * (R ^ n * ‖x‖)) := mul_le_mul_of_nonneg_left
      ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _)))
      (inv_nonneg.mpr (pow_pos ht n).le)
    _ = _ := by rw [div_pow, div_eq_mul_inv]; ring

theorem Graph.preserves_zero (gq : Graph P q) (hq : Measurable[m] q) (hR : 0 ≤ R) :
    PreservesZero P {w | R < |q w|} := by
  intro x hx
  have ha : ∀ᵐ w ∂μ, ∀ u : {u : ℚ // R < (u : ℝ)},
      (u.val : ℝ) ≤ |q w| → (P x).val w = 0 :=
    ae_all_iff.mpr fun u => gq.outside hq hR u.property hx
  filter_upwards [ha] with w hw
  intro h
  obtain ⟨u,h₁,h₂⟩ := exists_rat_btwn (show R < |q w| from h)
  exact hw ⟨u,h₁⟩ h₂.le

theorem Graph.measurable (gq : Graph P q) (hp : IsSelfAdjoint P) (hq : Measurable[m] q) :
    Measurable[record P hp] q := by
  apply measurable_of_Iic
  intro a
  have he : q ⁻¹' Iic a = ⋃ n : ℕ, {w | |q w - (a - n)| ≤ (n : ℝ)} := by
    ext w
    rw [mem_preimage, mem_Iic, mem_iUnion]
    constructor
    · intro h
      obtain ⟨n,hn⟩ := exists_nat_ge (a - q w)
      refine ⟨n, ?_⟩
      change |q w - (a - n)| ≤ (n : ℝ)
      refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith [Nat.cast_nonneg (α := ℝ) n]
    · rintro ⟨n,hn⟩
      have h := (abs_le.mp (show |q w - (a - n)| ≤ (n : ℝ) from hn)).2
      linarith
  rw [he]
  apply MeasurableSet.iUnion
  intro n
  have hm : Measurable[m] (fun w => q w - (a - n)) := hq.sub measurable_const
  have hv : MeasurableSet[record P hp] {w | (n : ℝ) < |q w - (a - n)|} :=
    ⟨measurableSet_lt measurable_const (continuous_abs.measurable.comp hm),
      (gq.sub_const (a - n)).preserves_zero hm (Nat.cast_nonneg _)⟩
  convert hv.compl using 1
  ext w
  change |q w - (a - n)| ≤ (n : ℝ) ↔ ¬ (n : ℝ) < |q w - (a - n)|
  exact not_lt.symm

theorem Graph.adapted (gq : Graph P q) (hp : IsSelfAdjoint P)
    (hq : AEStronglyMeasurable[m] q μ) : AEStronglyMeasurable[record P hp] q μ :=
  ⟨hq.mk q, ((gq.congr hq.ae_eq_mk).measurable hp
    hq.stronglyMeasurable_mk.measurable).stronglyMeasurable, hq.ae_eq_mk⟩

end StressTensor.IsingIII.Generation.Multiplier
end
