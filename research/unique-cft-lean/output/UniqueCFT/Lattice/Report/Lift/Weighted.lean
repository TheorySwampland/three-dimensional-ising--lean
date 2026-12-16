module

public import UniqueCFT.Lattice.Report.Lift.Diagonal

/-! Diagonal control of the unweighted absolute distances suffices
for every bounded continuous test. One sequence therefore handles
the entire non-countable test family. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open MeasureTheory Filter QFTModel.Ising3D
open scoped Topology Classical BoundedContinuousFunction

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {s : ℕ → ℕ}
    {g : ℕ → TemperedField → ℝ} {f : TemperedField → ℝ}

theorem weight_difference {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ]
    {X : Ω → TemperedField} (hX : Continuous X)
    {u v : TemperedField → ℝ} (hu : Continuous u) (hv : Continuous v)
    (F : TemperedField →ᵇ ℝ) :
    dist (∫ σ, F (X σ)*u (X σ) ∂ρ) (∫ σ, F (X σ)*v (X σ) ∂ρ) ≤
      ‖F‖*(∫ σ, |u (X σ)-v (X σ)| ∂ρ) := by
  have hi := ((F.continuous.comp hX).mul (hu.comp hX)).integrable_of_hasCompactSupport
    (μ := ρ) (.of_compactSpace _)
  have hj := ((F.continuous.comp hX).mul (hv.comp hX)).integrable_of_hasCompactSupport
    (μ := ρ) (.of_compactSpace _)
  have hk := ((hu.comp hX).sub (hv.comp hX)).abs.integrable_of_hasCompactSupport
    (μ := ρ) (.of_compactSpace _)
  change Integrable (fun σ => F (X σ)*u (X σ)) ρ at hi
  change Integrable (fun σ => F (X σ)*v (X σ)) ρ at hj
  rw [Real.dist_eq,← integral_sub hi hj,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hk.const_mul ‖F‖)
      (.of_forall fun σ => ?_))
  change |F (X σ)*u (X σ)-F (X σ)*v (X σ)| ≤ ‖F‖*|u (X σ)-v (X σ)|
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right
    ((Real.norm_eq_abs _).symm.trans_le (F.norm_coe_le_norm _)) (abs_nonneg _)

theorem Width.weighted (w : Width ν p μ s)
    (hc : ∀ j, Continuous (g j)) (hb : ∀ j X, |g j X| ≤ 1)
    (hf : ∀ X, |f X| ≤ 1)
    (ht : ∀ᵐ X ∂μ.toMeasure, Tendsto (fun j => g j X) atTop (𝓝 (f X)))
    (hd : ∀ m, Tendsto (fun j => ∫ σ, |g j (lattice ν p (s j) σ) -
      g m (lattice ν p (s j) σ)| ∂ν.val.toMeasure)
      atTop (𝓝 (∫ X, |f X - g m X| ∂μ.toMeasure))) (F : TemperedField →ᵇ ℝ) :
    Tendsto (fun j => ∫ σ, F (lattice ν p (s j) σ)*g j (lattice ν p (s j) σ)
      ∂ν.val.toMeasure) atTop (𝓝 (∫ X, F X*f X ∂μ.toMeasure)) := by
  have hF (j : ℕ) (X : TemperedField) : |F X*g j X| ≤ ‖F‖ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb j X)).trans
      ((Real.norm_eq_abs _).symm.trans_le (F.norm_coe_le_norm _))
  have hD : Tendsto (fun j => ∫ X, F X*g j X ∂μ.toMeasure) atTop
      (𝓝 (∫ X, F X*f X ∂μ.toMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
      (fun j => (F.continuous.mul (hc j)).aestronglyMeasurable) (integrable_const _)
      (fun j => .of_forall fun X => ?_) ?_
    · rw [Real.norm_eq_abs]; exact hF _ _
    filter_upwards [ht] with X hx
    exact hx.const_mul _
  have hm := aestronglyMeasurable_of_tendsto_ae atTop
    (fun j => (hc j).aestronglyMeasurable) ht
  have hE : Tendsto (fun j => ∫ X, |f X-g j X| ∂μ.toMeasure) atTop (𝓝 0) := by
    rw [← integral_zero TemperedField ℝ (μ := μ.toMeasure)]
    refine tendsto_integral_of_dominated_convergence (fun _ => 2)
      (fun j => continuous_abs.comp_aestronglyMeasurable (hm.sub (hc j).aestronglyMeasurable)) (integrable_const _)
      (fun j => .of_forall fun X => ?_) ?_
    · rw [Real.norm_eq_abs,abs_abs]
      exact (abs_sub _ _).trans ((add_le_add (hf X) (hb j X)).trans_eq (by norm_num))
    filter_upwards [ht] with X hx
    simpa only [sub_self,abs_zero] using (hx.const_sub (f X)).abs
  have h0 := (hE.const_mul ‖F‖).add (hD.dist (tendsto_const_nhds
    (x := (∫ X, F X*f X ∂μ.toMeasure))))
  rw [mul_zero,dist_self,add_zero] at h0
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨m,hε⟩ := (h0.eventually (gt_mem_nhds he)).exists
  have hu := w.test (F.continuous.mul (hc m)) (hF m)
  have hl := ((hd m).const_mul ‖F‖).add (hu.dist
    (tendsto_const_nhds (x := (∫ X, F X*f X ∂μ.toMeasure))))
  filter_upwards [hl.eventually (gt_mem_nhds hε)] with j hj
  exact lt_of_le_of_lt ((dist_triangle _ _ _).trans
    (add_le_add_left (weight_difference (ρ := ν.val.toMeasure)
      (lattice_continuous ν p (w.pos j)) (hc j) (hc m) F) _)) hj

end UniqueCFT.Report.Lift
end
