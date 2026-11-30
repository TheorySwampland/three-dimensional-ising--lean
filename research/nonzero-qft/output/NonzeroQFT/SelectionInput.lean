module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.ContinuumField

/-! Lattice inputs and a fixed compact probe for the susceptibility selection. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom MeasureTheory Filter
open scoped BigOperators Topology

/-- The spin correlation at displacement `h`, based at the origin. -/
def spinCorrelation (ν : CriticalState) (h : Site) : ℝ :=
  ∫ σ, spinValue σ 0 * spinValue σ h ∂ν.val.toMeasure

/-- Critical susceptibility summed over the cube with lattice radius `N`. -/
def boxSusceptibility (ν : CriticalState) (N : ℕ) : ℝ :=
  ∑ x ∈ box N, spinCorrelation ν x

/-- Lattice correlation inputs used in the shell selection. Translation invariance identifies
spin pair expectations with the correlation at their relative displacement.
Superlinear susceptibility follows, for example, from the critical lower bound
χ(N) ≥ c N^(4/3) in the susceptibility manuscript. -/
structure SelectionInput (ν : CriticalState) : Prop where
  nonneg : ∀ h, 0 ≤ spinCorrelation ν h
  translate : ∀ x h, (∫ σ, spinValue σ x * spinValue σ (x + h) ∂ν.val.toMeasure) =
    spinCorrelation ν h
  growth : ∀ C : ℝ, ∃ n : ℕ, 0 < n ∧ C < boxSusceptibility ν n / (n : ℝ)

theorem SelectionInput.correlate {ν : CriticalState} (s : SelectionInput ν) (x y : Site) :
    (∫ σ, spinValue σ x * spinValue σ y ∂ν.val.toMeasure) = spinCorrelation ν (y - x) := by
  simpa only [add_sub_cancel] using s.translate x (y - x)

@[simp] theorem spinCorrelation_zero (ν : CriticalState) : spinCorrelation ν 0 = 1 := by
  unfold spinCorrelation
  have h (σ : SpinConfiguration) : spinValue σ 0 * spinValue σ 0 = 1 := by
    cases he : σ 0 <;> simp [spinValue, he]
  simp [h]

theorem SelectionInput.susceptibility_pos {ν : CriticalState} (s : SelectionInput ν) (N : ℕ) :
    0 < boxSusceptibility ν N := by
  apply lt_of_lt_of_le (show 0 < spinCorrelation ν 0 by simp)
  apply Finset.single_le_sum (fun x _ => s.nonneg x)
  simp [box, Fintype.mem_piFinset]

def selectionProbeBump : ContDiffBump (0 : Point 2) :=
  ⟨1/4, 1/2, by norm_num, by norm_num⟩

/-- A probe equal to one at the origin and supported in the cube of radius one half.
Two contributing sites are then separated by at most N lattice spacings at mesh 1/N. -/
def selectionProbe : NormalizationProbe where
  test := selectionProbeBump.hasCompactSupport.toSchwartzMap selectionProbeBump.contDiff
  nonnegative := selectionProbeBump.nonneg'
  nonzero := by
    intro h
    have hz := congrArg (fun f : RealTest => f 0) h
    change selectionProbeBump 0 = 0 at hz
    rw [selectionProbeBump.one_of_mem_closedBall (Metric.mem_closedBall_self selectionProbeBump.rIn_pos.le)] at hz
    exact one_ne_zero hz

@[simp] theorem selectionProbe_zero : selectionProbe.test 0 = 1 :=
  selectionProbeBump.one_of_mem_closedBall (Metric.mem_closedBall_self selectionProbeBump.rIn_pos.le)

theorem selectionProbe_le_one (u : Point 2) : selectionProbe.test u ≤ 1 :=
  selectionProbeBump.le_one

theorem selectionProbe_compact : HasCompactSupport (selectionProbe.test : Point 2 → ℝ) :=
  selectionProbeBump.hasCompactSupport

theorem selectionProbe_lattice_support (N : ℕ) (hN : 0 < N) (x : Site)
    (hx : selectionProbe.test (latticePoint (N : ℝ)⁻¹ x) ≠ 0) : x ∈ box (N / 2) := by
  change latticePoint (N : ℝ)⁻¹ x ∈ Function.support selectionProbeBump at hx
  rw [selectionProbeBump.support_eq, Metric.mem_ball, dist_zero_right] at hx
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have hbound := (norm_le_pi_norm (latticePoint (N : ℝ)⁻¹ x) i).trans_lt hx
  change |(N : ℝ)⁻¹ * (x i : ℝ)| < 1 / 2 at hbound
  rw [abs_mul, abs_of_pos (inv_pos.mpr hp), ← div_eq_inv_mul] at hbound
  have hh := (div_lt_iff₀ hp).mp hbound
  obtain ⟨hl, hu⟩ := abs_lt.mp hh
  have hl' : -(N : ℤ) < 2 * x i := by exact_mod_cast (show -(N : ℝ) < 2 * (x i : ℝ) by linarith)
  have hu' : 2 * x i < (N : ℤ) := by exact_mod_cast (show 2 * (x i : ℝ) < N by linarith)
  omega

/-- Product evaluation of a probe law is the corresponding lattice product in probe units. -/
theorem probeFieldLaw_product_integral (ν : CriticalState) (p : NormalizationProbe)
    {a : ℝ} (h : IsMagnetizationAtMesh a) (f g : RealTest) :
    (∫ ω : TemperedField, ω f * ω g ∂(probeFieldLaw ν p a).toMeasure) =
      (normalization ν p a ^ 2)⁻¹ *
        ∫ σ, rawMagnetization a σ f * rawMagnetization a σ g ∂ν.val.toMeasure := by
  have hm : Measurable (normalizedMagnetization ν p a) :=
    (continuous_const_smul _).measurable.comp h.2
  have heval (u : RealTest) : Continuous (fun ω : TemperedField => ω u) :=
    continuous_eval_const u
  rw [probeFieldLaw, ProbabilityMeasure.toMeasure_map, MeasureTheory.integral_map (f := fun ω : TemperedField => ω f * ω g) hm.aemeasurable
    ((heval f).mul (heval g)).measurable.aestronglyMeasurable, ← integral_const_mul]
  congr 1
  funext σ
  change ((normalization ν p a)⁻¹ * rawMagnetization a σ f) *
    ((normalization ν p a)⁻¹ * rawMagnetization a σ g) = _
  rw [← inv_pow]
  ring

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
