module

public import NonzeroQFT.WickDecay
public import NonzeroQFT.Magnetization
public import NonzeroQFT.WickFactorial
public import NonzeroQFT.WickBox
public import NonzeroQFT.OSCorrelationPositivity
public import NonzeroQFT.SelectionBlockSum

/-! Wick domination and block covariance estimates control a single polynomial source
uniformly at every positive reciprocal integer mesh. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory Filter

/-- For a finite positive smearing, its Gaussian pairing bounds and its second
moment bound imply the factorial estimate at every order. -/
theorem HasSpinWickBound.finite_smeared_moment_le {ν : ProbabilityMeasure SpinConfiguration}
    (hw : HasSpinWickBound ν) (F : Finset Site) (w : Site → ℝ) (hw₀ : ∀ x ∈ F, 0 ≤ w x)
    (n : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (hvar : (∫ σ, (∑ x ∈ F, w x * spinValue σ x)^2 ∂ν.toMeasure) ≤ L^2) :
    (∫ σ, (∑ x ∈ F, w x * spinValue σ x)^n ∂ν.toMeasure) ≤
      (2*L)^n * Real.sqrt (n.factorial : ℝ) := by
  let X (σ : SpinConfiguration) := ∑ x ∈ F, w x * spinValue σ x
  have hc : Continuous X := by simpa only [X, zero_add] using continuous_weighted_block F 0 w
  have hc₂ : Continuous fun σ => (X σ^n)^2 := (hc.pow n).pow 2
  have hmem : MemLp (fun σ => X σ^n) 2 ν.toMeasure :=
    (memLp_two_iff_integrable_sq (hc.pow n).measurable.aestronglyMeasurable).2
      (hc₂.integrable_of_hasCompactSupport (.of_compactSpace _))
  exact NonzeroQFT.moment_le_sqrt_factorial_of_even n hL hmem hvar
    (hw.integral_finset_spin_pow_le F w hw₀ n)

/-- The tiled variance estimate for any finite truncation of the polynomially
decaying source provides the OS growth bound for the prescribed mesh sequence. -/
theorem CriticalState.weightedMomentGrowth_of_spinWick
    (ν : CriticalState) (hw : HasSpinWickBound ν.val)
    (N : ℕ → ℕ) (hN : ∀ j, 0 < N j) :
    WeightedMomentGrowth ν.val selectionProbe (fun j => (N j : ℝ)⁻¹) := by
  obtain ⟨D, hD, hD₀, htile⟩ := exists_tile_insertionDecay_bound
  let L := ∑' k, D k
  have hL : 0 ≤ L := tsum_nonneg hD₀
  refine ⟨4, 2*L, by norm_num, by positivity, fun n _ => Eventually.of_forall fun j F => ?_⟩
  let a := (N j : ℝ)⁻¹
  let u (x : Site) := insertionDecay 4 (latticePoint a x)
  let c := (normalization ν.val selectionProbe a)⁻¹ * a^3
  let X (σ : SpinConfiguration) := c * ∑ x ∈ F, u x * spinValue σ x
  have ha : 0 < a := inv_pos.mpr (Nat.cast_pos.mpr (hN j))
  have hc : 0 ≤ c := mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (pow_nonneg ha.le _)
  have hu (x : Site) : 0 ≤ u x := by unfold u insertionDecay; positivity
  have hid (σ : SpinConfiguration) : (∑ x ∈ F, (c * u x) * spinValue σ x) = X σ := by
    simp only [X, Finset.mul_sum, mul_assoc]
  have hfld (σ : SpinConfiguration) : finiteWeightedMagnetization ν.val selectionProbe a 4 F σ = X σ :=
    hid σ
  have ⟨hmem, hnorm⟩ := ν.memLp_and_lpNorm_finite_smeared_le
    (N j) (hN j) (isMagnetizationAtMesh ha) F u D hD hD₀ (fun x _ => htile (N j) (hN j) x)
  change lpNorm X 2 ν.val.toMeasure ≤ L at hnorm
  change MemLp X 2 ν.val.toMeasure at hmem
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hmem.aestronglyMeasurable] at hnorm
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hnorm
  rw [← one_div (2 : ℝ), ← Real.sqrt_eq_rpow] at hnorm
  have hvar : (∫ σ, X σ^2 ∂ν.val.toMeasure) ≤ L^2 :=
    (Real.sqrt_le_iff.mp hnorm).2
  have hbound := hw.finite_smeared_moment_le F (fun x => c * u x)
    (fun x _ => mul_nonneg hc (hu x)) n hL (by simpa only [hid] using hvar)
  change (∫ σ, finiteWeightedMagnetization ν.val selectionProbe a 4 F σ ^ n ∂ν.val.toMeasure) ≤ _
  simpa only [hfld, hid] using hbound

/-- The finite free-box Wick inequality supplies weighted lattice correlation growth on every
sequence of reciprocal integer meshes of the critical state. -/
theorem HasFreeBoxWickBound.weightedCorrelationGrowth
    (hw : HasFreeBoxWickBound criticalBeta) (ν : CriticalState) (N : ℕ → ℕ)
    (hN : ∀ j, 0 < N j) :
    WeightedCorrelationGrowth ν.val selectionProbe (fun j => (N j : ℝ)⁻¹) :=
  ν.weightedCorrelationGrowth (fun j => inv_pos.mpr (Nat.cast_pos.mpr (hN j)))
    (ν.weightedMomentGrowth_of_spinWick (hw.hasSpinWickBound ν.property) N hN)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
