module

public import UniqueCFT.Entropy.Repair.CapAverage
public import UniqueCFT.Entropy.Loop.Growth

/-! Fixed-mesh observations of the lattice scalar rates, disk remainders
and pressure-weighted horizontal forces on a compact test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Geometry Real MeasureTheory Set Filter Metric

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {S : Finset Site → ℝ} {M η C : ℝ} {x y β : Ω → ℝ} {I : ℝ → ℝ → ℝ → ℝ}

theorem StripEntropy.observed_root (h : StripEntropy S M) (hx : Measurable x) :
    Observed μ (fun w => rootMean S (x w)) :=
  ⟨(rootMean_antitone h.submod h.site).measurable.comp hx, M,
    Eventually.of_forall fun _ => rootMean_abs_le h.site _⟩

theorem StripEntropy.observed_disk (h : StripEntropy S M) (hx : Observed μ x)
    (hp : ∀ w, 0 < x w) : Observed μ (fun w => diskRemainder S (x w)) := by
  have hm : Measurable (fun w => diskRemainder S (x w)) := by
    simpa only [Function.comp_def, diskLog, exp_log (hp _)] using
      h.continuous_disk.measurable.comp (measurable_log.comp hx.measurable)
  have ht := (Observed.const μ (π * stripCeiling S)).mul hx
  have hd : Observed μ (fun w => diskCost S (x w)) := by
    have he (w : Ω) : diskCost S (x w) =
        diskRemainder S (x w) + π * stripCeiling S * x w := (sub_add_cancel _ _).symm
    have hu : Measurable (fun w => diskCost S (x w)) := by
      simp_rw [he]
      exact hm.add ht.measurable
    obtain ⟨B,hB⟩ := (((Observed.const μ π).mul (hx.mul hx)).mul (Observed.const μ M)).bounded
    refine ⟨hu, B, ?_⟩
    filter_upwards [hB] with w hw
    have h₁ : 0 ≤ diskCost S (x w) := average_nonneg h.nonneg _
    have h₂ := average_le_area h.site h.empty (window_ball 0 (x w))
    rw [area_ball _ (hp w).le, sq] at h₂
    rw [abs_of_nonneg h₁]
    exact h₂.trans ((le_abs_self _).trans hw)
  exact hd.sub ht

theorem ForceControl.observed (h : ForceControl I η C) (hx : Observed μ x)
    (hy : Observed μ y) (hb : Measurable β) (hx' : ∀ w, 0 < x w) (hy' : ∀ w, 0 < y w)
    (he : ∀ᵐ w ∂μ, β w ∈ Ioc 0 η) :
    Observed μ (fun w => (x w + y w) * I (x w) (y w) (β w)) := by
  have hm := h.measurable.comp ((hx.measurable.prodMk hy.measurable).prodMk hb)
  refine ⟨(hx.add hy).measurable.mul hm, ?_⟩
  have hz := ((Observed.const μ 3).add hx).add hy
  obtain ⟨B,hB⟩ := ((Observed.const μ C).mul (hz.mul hz)).bounded
  refine ⟨B, ?_⟩
  filter_upwards [hB, he] with w hw hβ
  rw [abs_of_nonneg (mul_nonneg (add_pos (hx' w) (hy' w)).le
    (h.nonneg _ _ (hx' w) (hy' w) _ hβ))]
  apply (h.upper _ _ (hx' w) (hy' w) _ hβ).trans
  apply le_trans _ ((le_abs_self _).trans hw)
  apply mul_le_mul_of_nonneg_left _ h.constant
  rw [← sq, sq_le_sq₀]
  · linarith only [log_le_sub_one_of_pos
      (show 0 < 2 + x w + y w by linarith [hx' w,hy' w])]
  · exact add_nonneg zero_le_one (log_nonneg (by linarith [hx' w,hy' w]))
  linarith [hx' w,hy' w]

end UniqueCFT.Entropy.Sweep
end
