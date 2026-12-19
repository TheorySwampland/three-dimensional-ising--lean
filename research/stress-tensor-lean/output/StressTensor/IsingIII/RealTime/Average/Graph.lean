module

public import StressTensor.IsingIII.RealTime.Average.Estimate
public import StressTensor.IsingIII.RealTime.Average.Kernel
public import StressTensor.IsingIII.RealTime.Band.Core

/-! Strong convergence in shifted-energy graphs. For a fixed input
it suffices to control the translated input after applying the bounded
operator. A graph estimate on the whole smooth domain gives this
continuity for every smooth input. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Average

open Filter MeasureTheory UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain
open scoped InnerProductSpace Topology ContDiff Convolution ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U : OneParameterUnitaryGroup E) (B : E →L[ℂ] E)
    {f : ℝ → ℝ} {x y : E}

section Power

variable {U}

theorem energy_inner (hx : x ∈ U.generatorDomain) (hy : y ∈ U.generatorDomain) :
    ⟪x, energy U y⟫_ℂ = ⟪energy U x, y⟫_ℂ := by
  have hd := (hasDerivAt_energy U hx).inner ℂ (hasDerivAt_energy U hy)
  simp only [inner_group, U.zero, one_apply_eq_self] at hd
  apply mul_left_cancel₀ Complex.I_ne_zero
  apply sub_eq_zero.mp
  simpa only [inner_smul_right, inner_smul_left, Complex.conj_I, neg_mul, sub_eq_add_neg]
    using hd.unique (hasDerivAt_const (0 : ℝ) ⟪x, y⟫_ℂ)

theorem power_inner (hx : SmoothVector U x) (hy : SmoothVector U y) (m : ℕ) :
    ⟪x, (Band.shift U)^[m] y⟫_ℂ = ⟪(Band.shift U)^[m] x, y⟫_ℂ := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
      ← ih (Band.shift_smooth hx), Band.shift, Band.shift, inner_add_right, inner_add_left,
      energy_inner hx.mem (Band.power_smooth hy m).mem]

theorem time_smooth (hx : SmoothVector U x) (t : ℝ) : SmoothVector U (U.U t x) := by
  unfold SmoothVector
  simp_rw [← Band.time_time U t _ _]
  exact ((U.U t).restrictScalars ℝ).contDiff.comp hx

theorem power_time (hx : SmoothVector U x) (t : ℝ) (m : ℕ) :
    (Band.shift U)^[m] (U.U t x) = U.U t ((Band.shift U)^[m] x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply', ih, Band.shift, map_add,
      ((Band.time_time U t).preserves_energy (Band.power_smooth hx m).mem).2]

end Power

/-- Move a graph coordinate inside a strong operator average by testing
against the dense smooth domain. -/
theorem power_op (hU : PositiveSpectrum U) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hx : SmoothVector U x) (hm : ∀ t, SmoothVector U (B (U.U t x))) (m : ℕ)
    (hcont : Continuous (fun t => (Band.shift U)^[m] (B (U.U t x)))) :
    (Band.shift U)^[m] (op U B hf.continuous hc x) =
      ∫ t, f t • U.U (-t) ((Band.shift U)^[m] (B (U.U t x))) := by
  have hg : Continuous (fun t => U.U (-t) ((Band.shift U)^[m] (B (U.U t x)))) :=
    (orbit_joint U).comp (continuous_id.neg.prodMk hcont)
  have hi : Integrable (fun t => f t • U.U (-t) ((Band.shift U)^[m] (B (U.U t x)))) :=
    (hf.continuous.smul hg).integrable_of_hasCompactSupport hc.smul_right
  apply (Schur.dense_smoothDomain hU).eq_of_inner_right ℂ
  intro z hz
  change SmoothVector U z at hz
  rw [power_inner hz (smooth U B hf hc hx) m, op_apply,
    ← integral_inner (integrable U B hf.continuous hc x), ← integral_inner hi]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_right, inner_smul_right,
    ← power_inner hz (time_smooth (hm t) (-t)) m, power_time (hm t)]

theorem strong_graph (hU : PositiveSpectrum U) (hx : SmoothVector U x)
    (hm : ∀ t, SmoothVector U (B (U.U t x))) (m : ℕ)
    (hcont : Continuous (fun t => (Band.shift U)^[m] (B (U.U t x)))) :
    Tendsto (fun n => (Band.shift U)^[m] (regularize U B n x))
      atTop (𝓝 ((Band.shift U)^[m] (B x))) := by
  have hg : Continuous (fun t => U.U (-t) ((Band.shift U)^[m] (B (U.U t x)))) :=
    (orbit_joint U).comp (continuous_id.neg.prodMk hcont)
  have ht := kernel_integral hg
  simp only [neg_zero, U.zero, one_apply_eq_self] at ht
  exact ht.congr fun n =>
    (power_op U B hU (kernel_smooth n) (kernel_compact n) hx hm m hcont).symm

theorem continuous_of_bound (hx : SmoothVector U x)
    (hm : ∀ v, SmoothVector U v → SmoothVector U (B v)) (m j : ℕ) (C : ℝ)
    (hB : ∀ v, SmoothVector U v →
      ‖(Band.shift U)^[m] (B v)‖ ≤ C * ‖(Band.shift U)^[j] v‖) :
    Continuous (fun t => (Band.shift U)^[m] (B (U.U t x))) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _)
    (g := fun s => C * ‖U.U s ((Band.shift U)^[j] x) - U.U t ((Band.shift U)^[j] x)‖)
    (fun s => ?_) ?_
  · rw [← Band.power_sub (hm _ (time_smooth hx s)) (hm _ (time_smooth hx t)), ← map_sub,
      ← power_time hx, ← power_time hx,
      ← Band.power_sub (time_smooth hx s) (time_smooth hx t)]
    exact hB _ ((Schur.smoothDomain U).sub_mem (time_smooth hx s) (time_smooth hx t))
  · simpa only [mul_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp ((U.continuous ((Band.shift U)^[j] x)).tendsto t)
        ).const_mul C

theorem strong_graph_of_bound (hU : PositiveSpectrum U) (hx : SmoothVector U x)
    (hm : ∀ v, SmoothVector U v → SmoothVector U (B v)) (m j : ℕ) (C : ℝ)
    (hB : ∀ v, SmoothVector U v →
      ‖(Band.shift U)^[m] (B v)‖ ≤ C * ‖(Band.shift U)^[j] v‖) :
    Tendsto (fun n => (Band.shift U)^[m] (regularize U B n x))
      atTop (𝓝 ((Band.shift U)^[m] (B x))) :=
  strong_graph U B hU hx (fun t => hm _ (time_smooth hx t)) m
    (continuous_of_bound U B hx hm m j C hB)

theorem strong_graph_op (hU : PositiveSpectrum U) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hx : SmoothVector U x) (m : ℕ) :
    Tendsto (fun n => (Band.shift U)^[m] (regularize U (op U B hf.continuous hc) n x))
      atTop (𝓝 ((Band.shift U)^[m] (op U B hf.continuous hc x))) :=
  strong_graph_of_bound U _ hU hx (fun _ hv => smooth U B hf hc hv) m m (cost m f * ‖B‖)
    fun _ hv => graph_bound U B hU hf hc hv m

end StressTensor.IsingIII.RealTime.Average
end
