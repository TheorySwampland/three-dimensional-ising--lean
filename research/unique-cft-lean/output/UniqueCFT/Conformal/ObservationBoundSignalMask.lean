module

public import UniqueCFT.Conformal.ObservationBoundSignalWindow
import IsingI.Auxiliary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform readout bounds for every sign of the deformation and every
deterministic observation mask on a fixed aligned grid. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Sampling
open QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius axialCorrelation)
open scoped RealInnerProductSpace

namespace StableMask

variable {X I Ω : Type*} [MeasurableSpace X] {μ : Measure X} {A : Set X}
    {V : Submodule ℝ (Lp ℝ 2 μ)} (hm : StableMask V A)

theorem signal_linear [Fintype I] (v : I → V) (σ : I → Ω → ℝ) :
    hm.signal (Signal.linear v σ) = Signal.linear (hm.signal v) σ := by
  funext ω
  apply Subtype.ext
  rw [hm.signal_coe]
  simp only [Signal.linear, Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum,
    map_smul, hm.signal_coe]

theorem norm_signal_sq_le (v : I → V) (i : I) : ‖hm.signal v i‖ ^ 2 ≤ ‖v i‖ ^ 2 := by
  have he := hm.select_norm_sq (v i) 0
  rw [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at he
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq he

end StableMask

namespace Spin

variable {ν : CriticalState} {p : NormalizationTest} {a Δ h : ℝ}
    {P : Grid a} {S : Finset Site} {V : Submodule ℝ ProfileSpace}
    {u : ↥S → V} {dose : Point 2 → ℝ} {A : Set (Point 2)}

theorem SignalVectors.mask (hu : SignalVectors ν p P dose Δ h V.subtypeₗᵢ u)
    (hm : StableMask V A) :
    SignalVectors ν p P (A.indicator dose) Δ h V.subtypeₗᵢ (hm.signal u) := by
  intro i
  change ⇑(hm.signal u i).val =ᵐ[volume] _
  rw [hm.signal_coe]
  filter_upwards [maskProjection_apply hm.measurable (u i).val, hu i] with x hx hx'
  change (u i).val x = _ at hx'
  by_cases ha : x ∈ A <;> simp [hx, ha, hx', siteProfile]

theorem SignalVectors.bounded_mask (hu : SignalVectors ν p P dose Δ h V.subtypeₗᵢ u)
    (hm : StableMask V A) {R L d : ℝ} (hb : BoundedReadout ν R L d u) :
    BoundedReadout ν R L d (hm.signal u) := by
  have hne (i : ↥S) (hi : hm.signal u i ≠ 0) : u i ≠ 0 := by
    intro hz
    have h := hm.norm_signal_sq_le u i
    rw [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
    exact (sq_pos_of_pos (norm_pos_iff.mpr hi)).not_ge h
  exact ⟨(hu.mask hm).orthogonal,
    fun i j hi hj => hb.diameter i j (hne i hi) (hne j hj),
    fun i => (hm.norm_signal_sq_le u i).trans (hb.dose i)⟩

namespace AlignedGrid

variable {μ : FieldLaw} {f : RealTest} {s : Scale} (G : AlignedGrid ν p μ Δ f s)

/-- In the aligned units the magnetic normalization dominates the axial
scale on the tail of the sequence. -/
theorem eventually_axial :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      axialCorrelation ν (G.m n) / normalization ν p (G.m n : ℝ)⁻¹ ^ 2 ≤ C := by
  obtain ⟨K, hK⟩ := EuclideanField.subsequential_limit_has_correlation_kernel ν p _ μ G.limit
  have h := TwoPoint.tendsto_radial G.limit hK zero_lt_one
  have h₀ := TwoPoint.radial_pos G.limit hK zero_lt_one
  refine ⟨radial K 1 + 1, add_pos h₀ zero_lt_one, ?_⟩
  simpa only [one_div, inv_inv, Nat.floor_natCast] using h.eventually_le_const (lt_add_one _)

/-- The transformed dose is bounded on the same compact support at all three signs. -/
theorem exists_imageDose_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ j x, imageDose G.dose Δ (timeParameter (signedStep s.h j)) x ≤ K := by
  choose C hC h using fun j => G.compactDose.imageDose_bound (G.regular.regular j) Δ
  obtain ⟨K, hK⟩ := Finite.exists_le C
  exact ⟨K, (hC 0).trans_le (hK 0), fun j x => (h j x).trans (hK j)⟩

namespace Report

variable {G} (e : G.Report)

/-- Every site family satisfies the physical diameter and dose bounds
with common constants. No cutoff order is imposed on unused sites. -/
theorem eventually_boundedReadout :
    ∃ L d : ℝ, 0 < L ∧ 0 < d ∧ ∀ᶠ n in atTop, ∀ j,
      BoundedReadout ν (G.m n : ℝ) L d (e.site n j) := by
  obtain ⟨K, hK, hw⟩ := G.exists_imageDose_bound
  obtain ⟨C, hC, hn⟩ := G.eventually_axial
  have hR := s.L_pos
  refine ⟨2 * (1 + 3 * s.L), 8 * K * C, by positivity, by positivity, ?_⟩
  filter_upwards [hn] with n hn'
  intro j
  exact (e.signalVectors n j).boundedReadout (hm := G.positive n) G.compactDose
    (G.regular.regular j) (G.regular.image j) hK (hw j) hC hn'

theorem eventually_bounded_mask :
    ∃ L d : ℝ, 0 < L ∧ 0 < d ∧ ∀ᶠ n in atTop, ∀ j S,
      BoundedReadout ν (G.m n : ℝ) L d ((e.stable n S).signal (e.site n j)) := by
  obtain ⟨L, d, hL, hd, hb⟩ := e.eventually_boundedReadout
  exact ⟨L, d, hL, hd, hb.mono fun n h j S =>
    (e.signalVectors n j).bounded_mask (e.stable n S) (h j)⟩

end Report
end AlignedGrid
end Spin
end UniqueCFT.Observation
end
