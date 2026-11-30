module

public import NonzeroQFT.ContactControl
public import NonzeroQFT.JointMeasureDensity
import NonzeroQFT.ContactSeparation
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! Joint moment measures have no mass on the coincidence diagonals. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom MeasureTheory Filter
open scoped ContDiff ENNReal NNReal Topology

/-- Small pairings near coincidences force the representing positive measure to vanish
on the coincidence locus. -/
theorem RepresentsJointMeasure.measure_coincidenceLocus_eq_zero {M : MomentDistribution}
    {n : ℕ} {ρ : Measure (Config 2 n)} (hρ : RepresentsJointMeasure M n ρ)
    (hcontact : NoDiagonalMass M) : ρ (coincidenceLocus 2 n) = 0 := by
  let : ρ.Regular := hρ.1
  have hD : IsClosed (coincidenceLocus 2 n) := by
    rw [← isOpen_compl_iff, ← setOf_injective_config_eq_compl_coincidenceLocus]
    exact isOpen_setOf_injective_config 2 n
  apply le_antisymm _ bot_le
  rw [hD.measurableSet.measure_eq_iSup_isCompact ρ]
  refine iSup_le fun K => iSup_le fun hKD => iSup_le fun hK => ?_
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  change ρ K ≤ (0 : ℝ≥0∞) + (ε : ℝ≥0∞)
  rw [zero_add]
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : Config 2 n)
  obtain ⟨R, hR⟩ := exists_nat_gt r
  have hKR := hr.trans (Metric.ball_subset_ball hR.le)
  obtain ⟨δ, hδ, hsmall⟩ := hcontact n R ε (by exact_mod_cast hε)
  let U := Metric.ball (0 : Config 2 n) (R : ℝ) ∩ (separationClosed n δ)ᶜ
  have hU : IsOpen U := Metric.isOpen_ball.inter (isClosed_separationClosed n δ).isOpen_compl
  have hKU : K ⊆ U := by
    intro x hx
    exact ⟨hKR hx, fun h => Set.disjoint_left.mp
      (disjoint_separationClosed_coincidenceLocus n hδ) h (hKD hx)⟩
  obtain ⟨ψ, hψ, hunit, hsupport, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hU hK.isClosed hKU
  have hψc : HasCompactSupport ψ := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R : ℝ))
    rw [hsupport]
    exact Set.inter_subset_left.trans Metric.ball_subset_closedBall
  let f : Test 2 n := (hψc.toSchwartzMap hψ).postcompCLM Complex.ofRealCLM
  have hf : HasCompactSupport (f : Config 2 n → ℂ) :=
    hψc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have heval (x : Config 2 n) : f x = (ψ x : ℂ) := rfl
  have hψmem (x : Config 2 n) : ψ x ∈ Set.Icc (0 : ℝ) 1 := hunit ⟨x, rfl⟩
  have hfmax (x : Config 2 n) : ‖f x‖ ≤ 1 := by
    rw [heval, Complex.norm_real, Real.norm_of_nonneg (hψmem x).1]
    exact (hψmem x).2
  have hflocal (x : Config 2 n) (hx : f x ≠ 0) :
      (∀ i, ‖x i‖ ≤ (R : ℝ)) ∧ ∃ i j, i ≠ j ∧ dist (x i) (x j) ≤ δ := by
    have hxψ : ψ x ≠ 0 := fun h => hx (by rw [heval, h, Complex.ofReal_zero])
    have hxU : x ∈ U := hsupport ▸ Function.mem_support.mpr hxψ
    have hxR : ‖x‖ < (R : ℝ) := by simpa only [Metric.mem_ball, dist_zero_right] using hxU.1
    refine ⟨fun i => (norm_le_pi_norm x i).trans hxR.le, ?_⟩
    by_contra! hsep
    apply hxU.2
    intro i j hij
    simpa only [dist_eq_norm] using (hsep i j hij).le
  have hpair := hsmall f 1 zero_le_one hfmax hflocal
  have hrepresentation : M n f = ((∫ x, ψ x ∂ρ : ℝ) : ℂ) := by
    rw [(hρ.2 f hf).2]
    simpa only [heval] using (integral_complex_ofReal (μ := ρ) (f := ψ))
  have hle : (∫ x, ψ x ∂ρ) ≤ (ε : ℝ) := by
    rw [hrepresentation, Complex.norm_real, mul_one] at hpair
    exact (Real.le_norm_self _).trans hpair
  have hint := hψ.continuous.integrable_of_hasCompactSupport hψc (μ := ρ)
  calc
    ρ K = ∫⁻ x, K.indicator 1 x ∂ρ := (lintegral_indicator_one hK.measurableSet).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (ψ x) ∂ρ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ K
      · simp [hx, (hone x).mp hx]
      · simp [hx]
    _ = ENNReal.ofReal (∫ x, ψ x ∂ρ) :=
      (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => (hψmem x).1)).symm
    _ ≤ (ε : ℝ≥0∞) := by
      simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hle

/-- The representing measure agrees with its restriction to configurations of distinct sites. -/
theorem RepresentsJointMeasure.restrict_injective_eq_self {M : MomentDistribution}
    {n : ℕ} {ρ : Measure (Config 2 n)} (hρ : RepresentsJointMeasure M n ρ)
    (hcontact : NoDiagonalMass M) :
    ρ.restrict {x | Function.Injective x} = ρ := by
  rw [setOf_injective_config_eq_compl_coincidenceLocus]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  simpa using hρ.measure_coincidenceLocus_eq_zero hcontact

/-- The separated Radon–Nikodym density represents the full joint moment measure when
the measure has no mass on the diagonals. -/
theorem RepresentsJointMeasure.withDensity_separatedJointDensity {M : MomentDistribution}
    {n : ℕ} {ρ : Measure (Config 2 n)} (hρ : RepresentsJointMeasure M n ρ)
    (hcontact : NoDiagonalMass M) (hac : ρ.restrict {x | Function.Injective x} ≪ volume) :
    (volume : Measure (Config 2 n)).withDensity (fun x => ENNReal.ofReal (separatedJointDensity ρ x)) =
      ρ := by
  let : ρ.Regular := hρ.1
  let μ := ρ.restrict {x : Config 2 n | Function.Injective x}
  have heq : (fun x => ENNReal.ofReal (separatedJointDensity ρ x)) =ᵐ[volume]
      μ.rnDeriv volume := by
    filter_upwards [Measure.rnDeriv_ne_top μ volume] with x hx
    exact ENNReal.ofReal_toReal hx
  rw [withDensity_congr_ae heq, Measure.withDensity_rnDeriv_eq _ _ hac]
  exact hρ.restrict_injective_eq_self hcontact

/-- On a reciprocal Ising mesh with the contact estimate, each limiting joint
distribution has a positive Radon measure given by a density on all configurations. -/
theorem CutoffJointConvergenceAlong.exists_jointMeasure_withDensity {ν : CriticalState}
    {N : ℕ → ℕ} {M : MomentDistribution} {l : Filter ℕ} [l.NeBot]
    (hc : CutoffJointConvergenceAlong ν.val selectionProbe (fun j => (N j : ℝ)⁻¹) M l)
    (hle : l ≤ atTop) (ha : IsMesh (fun j => (N j : ℝ)⁻¹))
    (hcontact : NoDiagonalMass M) (n : ℕ) :
    ∃ ρ : Measure (Config 2 n), RepresentsJointMeasure M n ρ ∧
      ρ (coincidenceLocus 2 n) = 0 ∧
      (volume : Measure (Config 2 n)).withDensity (fun x => ENNReal.ofReal (separatedJointDensity ρ x)) =
        ρ := by
  obtain ⟨ρ, hρ⟩ := hc.exists_jointMeasure ha.1 n
  have hac := absolutelyContinuous_injective_of_separated_le ρ
    (hc.measure_le_on_separated_region hle ha hρ)
  exact ⟨ρ, hρ, hρ.measure_coincidenceLocus_eq_zero hcontact,
    hρ.withDensity_separatedJointDensity hcontact hac⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
