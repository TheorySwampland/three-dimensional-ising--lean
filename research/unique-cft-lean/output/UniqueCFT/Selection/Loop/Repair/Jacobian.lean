module

public import UniqueCFT.Selection.Loop.Repair.Sweep

/-! The transformed lower-cap payment on one fixed sum of the two
original radii. The pointwise comparison is required only where
the moved angle lies in the physical aperture. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop.Lower

open MeasureTheory Set Real UniqueCFT.Geometry RepairArc Entropy Sweep Repair
open scoped ENNReal Classical

variable {S : Finset Site → ℝ} {N a β T : ℝ} {H : ℂ → ℝ≥0∞}

theorem slice_jacobian (hN : 0 < N) (hb : β ∈ Ioc (0:ℝ) (1/100)) (hH : Measurable H)
    (hp : ∀ r ∈ Icc (2:ℝ) 4, T-r ∈ Icc 2 4 → ∀ x s, (x,s) ∈ window →
      x = RepairRadius.outer (1-cos (3*β)) (T-r) r → s = RepairRadius.small r →
      ∀ ψ ∈ Icc (π/4) (π/2), ∀ φ ∈ Ioo 0 (2*β), sweep r β φ ∈ Ioo 0 (β/2) →
      ENNReal.ofReal |readAt S (lowerSide N (x-2*s) s ψ) (N*s) β (sweep r β φ) -
        readAt S (startSide (FourArc.region (N*(x-2*s)) (N*s) a) N (x-2*s) s a)
          (N*s) β (sweep r β φ)| ≤ H (N • bend (RepairArc.ray r (3*β-φ)))) :
    slice S N a β T ≤ 32768 / ENNReal.ofReal β * ∫⁻ z, H z := by
  let F (r φ : ℝ) := H (N • bend (RepairArc.ray r (3*β-φ)))
  let A := Icc (2:ℝ) 4 ∩ {r | T-r ∈ Icc 2 4}
  have hA : MeasurableSet A := measurableSet_Icc.inter
    ((measurable_const.sub measurable_id') measurableSet_Icc)
  let G (r : ℝ) := ∫⁻ φ in Ioo 0 (2*β), ENNReal.ofReal (N^2*β^2)*F r φ
  have hG : (∫⁻ r in A, G r) ≤ 2048 * ∫⁻ z, H z :=
    (lintegral_mono_set inter_subset_left).trans (RepairArc.area hN hb hH)
  calc
    _ ≤ 16 / ENNReal.ofReal β * ∫⁻ r in A, G r := by
      have hn : 16 / ENNReal.ofReal β ≠ ⊤ := ENNReal.div_ne_top (by norm_num)
        (ENNReal.ofReal_pos.mpr hb.1).ne'
      rw [slice,← lintegral_const_mul' _ _ hn]
      refine setLIntegral_mono' hA fun r hr => ?_
      let x := RepairRadius.outer (1-cos (3*β)) (T-r) r
      let s := RepairRadius.small r
      change charge S N a β x s ≤ _
      unfold charge
      by_cases hw : (x,s) ∈ window
      · rw [ite_eq_left hw]
        have hs : 0 < s := lt_of_lt_of_le (by norm_num) (radii hw).2.1
        have hR : 0 < x-2*s+s := by linarith only [(radii hw).1.1,hs]
        have he : G r = ENNReal.ofReal (N^2*β^2)*∫⁻ φ in Ioo 0 (2*β), F r φ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        rw [he,lowerLoss,ENNReal.ofReal_mul hR.le,ENNReal.ofReal_mul (half_pos hb.1).le]
        refine le_trans ?_ (coefficient hw hb.1 N _)
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ bot_le) bot_le
        refine angle_bound (fun ψ => mismatch_nonneg _ _ _ _ hs.le _) ?_
        intro ψ hψ
        rw [mismatch,ENNReal.ofReal_mul (mul_nonneg (sq_nonneg N) hs.le)]
        apply mul_le_mul_of_nonneg_left _ bot_le
        exact sweep_bound hr.1 hb (hp r hr.1 hr.2 x s hw rfl rfl ψ hψ)
      rw [ite_eq_right hw]
      exact bot_le
    _ ≤ 16 / ENNReal.ofReal β * (2048 * ∫⁻ z, H z) := mul_le_mul_of_nonneg_left hG bot_le
    _ = _ := by rw [div_eq_mul_inv,div_eq_mul_inv,mul_left_comm,← mul_assoc]; ring

end UniqueCFT.Selection.Loop.Lower
end
