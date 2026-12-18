module

public import StressTensor.Probe.Detection.Basic
public import StressTensor.Probe.Law
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Measuring a single polarization by an exterior magnetic pair, without
using a mixed kernel or a three-point coefficient. Neither the central
weight nor the response is required to have a prescribed sign. -/

@[expose] public section
noncomputable section
namespace StressTensor.Probe

open MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Unit (Channel window)
open StressTensor.Joint (probeScale StressAt)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {z : ℝ → NormalizationFactor}
    {μ η : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ} {L : ℝ → ℝ × ℝ}
    {B : Lower.Insertion η} {ρ : RealTest} {f : Fin 2 → RealTest}

/-- Exact identity in the finite box, including degenerate choices of
the two denominators. The sign comes from the one-ring template. -/
theorem raw_window (j : Channel) (ν : CriticalState) (z : ℝ → NormalizationFactor)
    {m : ℕ} (u : Fin m → RealTest) (ℓ : ℝ × ℝ)
    (hi : ∀ x ∈ tsupport ⇑ρ, ‖x‖ < 1 / 8) {S : ℝ} (hs : 0 < S) :
    window ν z ρ u S j.raw / j.amount ℓ =
      -smearedMoment ν z ℓ S⁻¹ (fun x => ρ x • j.polarization) u := by
  rw [smearedMoment, tsum_eq_sum (s := box ⌊S⌋₊), window,
    Finset.sum_div, ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [← integral_const_mul, ← integral_div, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only [contract_comm (latticeTensor ℓ _ _), contract_smul_left,
      j.contraction, Unit.magnetic]
    ring
  intro x hx
  have hz : ρ (latticePoint S⁻¹ x) = 0 := by
    by_contra h
    exact hx (Unit.central_site hs (hi _ (subset_tsupport _ h)))
  simp [hz, contract]

theorem raw_test (j : Channel) (hi : ∀ x ∈ tsupport ⇑ρ, ‖x‖ < 1 / 8) :
    IsTensorTest (fun x => ρ x • j.polarization) := by
  have hc : HasCompactSupport ⇑ρ := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1/8))
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hi x (subset_tsupport _ hx)).le
  have hs : j.polarization.IsSymm := by
    cases j
    · exact Measurement.shear_symmetric
    exact Measurement.symmetricProbe_symm 1
  refine ⟨hc.smul_right (f' := fun _ => j.polarization), ?_, ?_⟩
  · intro x
    show (ρ x • j.polarization).transpose = _
    rw [Matrix.transpose_smul, hs.eq]
  intro i k
  exact (ρ.smooth _).mul (contDiff_const (c := j.polarization i k))

theorem raw_clear (j : Channel) (hi : ∀ x ∈ tsupport ⇑ρ, ‖x‖ < 1 / 8)
    (ho : ∀ i, ∀ y ∈ tsupport ⇑(f i), 1 / 2 < ‖y‖) :
    Lower.Clear (fun x => ρ x • j.polarization) f (1/4) := by
  intro x hx i y hy
  have he := hi x (tsupport_smul_subset_left ⇑ρ (fun _ => j.polarization) hx)
  linarith only [he, ho i y hy, norm_le_norm_sub_add y x]

/-- The unit of each magnetic window is the physical field unit. Only
the single-insertion limit is needed at the varying stress scales. -/
theorem raw_limit (j : Channel) (h : IsFullScalingLimit ν p η)
    (hw : IsMagneticCFTLimit ν z μ R Δ) (hs : StressAt ν p η L B)
    (hi : ∀ x ∈ tsupport ⇑ρ, ‖x‖ < 1 / 8) (hf : IsCompactFamily f)
    (ho : ∀ i, ∀ y ∈ tsupport ⇑(f i), 1 / 2 < ‖y‖) :
    Tendsto (fun S => window ν z ρ f S j.raw / j.amount (L S)) atTop
      (𝓝 (-(probeScale μ p ^ 2 * ∫ x,
        Lower.Window.response B (fun y => ρ y • j.polarization) f (1/4) x))) := by
  obtain ⟨a, _, ha, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hl := Lower.Window.exterior_limit (h.isSubsequentialScalingLimit (a := a) ⟨ha, ht⟩)
    hs (of_full hw p h).2 hw.1.1 hw.2.1.nonzero hf (raw_test j hi) (by norm_num : (0 : ℝ) < 1/4)
    (raw_clear j hi ho)
  refine (hl.comp tendsto_inv_atTop_nhdsGT_zero).neg.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with S hS
  rw [Function.comp_apply, inv_inv]
  exact (raw_window j ν z f (L S) hi hS).symm

theorem raw_linear (h : IsFullScalingLimit ν p η) (hs : StressAt ν p η L B) :
    Lower.Linear B := by
  obtain ⟨a, _, ha, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨_, _, ⟨w⟩⟩ := UniqueCFT.Transfer.exists_realization
    (h.isSubsequentialScalingLimit (a := a) ⟨ha, ht⟩)
  exact Lower.Window.linear_of_stress w hs

theorem raw_pair_limit (j : Channel) (h : IsFullScalingLimit ν p η)
    (hw : IsMagneticCFTLimit ν z μ R Δ) (hs : StressAt ν p η L B)
    (hm : Lower.Magnetic η Δ) (u v : RealTest)
    (hi : ∀ x ∈ tsupport ⇑ρ, ‖x‖ < 1 / 8) (hf : IsCompactFamily ![u,v])
    (ho : ∀ i, ∀ y ∈ tsupport ⇑(![u,v] i), 1 / 2 < ‖y‖) :
    Tendsto (fun S => window ν z ρ ![u,v] S j.raw / j.amount (L S)) atTop
      (𝓝 (-(probeScale μ p ^ 2 * ∫ x,
        ρ x * ⟪B x (1/4) j.polarization, hm.vector u v⟫))) := by
  have he (x : Point 2) :
      Lower.Window.response B (fun y => ρ y • j.polarization) ![u,v] (1/4) x =
        ρ x * ⟪B x (1/4) j.polarization, hm.vector u v⟫ := by
    obtain ⟨T, hT⟩ := raw_linear h hs x (1/4) (by norm_num)
    unfold Lower.Window.response Lower.pairing
    rw [← hm.vector_pair, hT, hT, map_smul, real_inner_smul_left]
    rfl
  simpa only [he] using raw_limit j h hw hs hi hf ho

end StressTensor.Probe
end
