module

public import UniqueCFT.Conformal.ObservationBoundRangeDose
public import UniqueCFT.Lattice.TwoPoint.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The exact conversion between the physical width of an observation layer
and the susceptibility units for a lattice window. Only the specified
scale-covariant subsequential limit is used.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Sampling
open QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius axialCorrelation)

open Overlap
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {S : Finset Site}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : E →ₗᵢ[ℝ] ProfileSpace} {v : ↥S → E}
    {D : Set (Point 2)} {u : Point 2 → ℝ} {a Δ h : ℝ} {P : Grid a}

/-- Conversion factor for an observation layer of physical width `r` at
mesh length `a`. It converges to the same constant for every fixed width. -/
def doseFactor (ν : CriticalState) (p : NormalizationTest) (Δ r a : ℝ) : ℝ :=
  r ^ (2 * Δ) * (axialCorrelation ν ⌊r / a⌋₊ / normalization ν p a ^ 2)

variable {r : ℝ} {μ : FieldLaw} {K : CorrelationKernel} {mesh : ℕ → ℝ}

theorem tendsto_doseFactor (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K) (hr : 0 < r) :
    Tendsto (fun n => doseFactor ν p Δ r (mesh n)) atTop (𝓝 (radial K 1)) := by
  have h := (TwoPoint.tendsto_radial hμ hK hr).const_mul (r ^ (2 * Δ))
  rw [TwoPoint.radial_power hμ hs hK hr, ← mul_assoc, ← Real.rpow_add hr,
    show 2 * Δ + -2 * Δ = (0 : ℝ) by ring, Real.rpow_zero, one_mul] at h
  exact h

theorem eventually_doseFactor (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K) (hr : 0 < r) :
    ∀ᶠ n in atTop, radial K 1 / 2 ≤ doseFactor ν p Δ r (mesh n) ∧
      doseFactor ν p Δ r (mesh n) ≤ 2 * radial K 1 := by
  have h := tendsto_doseFactor hμ hs hK hr
  have hp := TwoPoint.radial_pos hμ hK zero_lt_one
  exact (h.eventually_const_le (by linarith)).and (h.eventually_le_const (by linarith))

theorem varianceScale_cell_mass (ν : CriticalState) (p : NormalizationTest) (Δ c : ℝ)
    {M : ℝ} (hM : 0 < M) (hr : 0 < r) :
    varianceScale ν (r * M) * ((normalization ν p M⁻¹)⁻¹ ^ 2 *
      ((2 / M) ^ 3 * (c * r ^ (2 * Δ - 3)))) =
        8 * c * doseFactor ν p Δ r M⁻¹ := by
  unfold varianceScale doseFactor
  rw [div_inv_eq_mul, show (2 * Δ - 3 : ℝ) = 2 * Δ - ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_sub hr, Real.rpow_natCast]
  rw [inv_pow, div_eq_mul_inv (axialCorrelation ν _)]
  field_simp
  ring

variable {m : ℕ} {hm : 0 < m} {c : ℝ}

theorem SignalVectors.dose_scaled_ge (hv : SignalVectors ν p (evenGrid hm) u Δ h L v)
    (hd : CompactDose D u) (hreg : ∀ x ∈ D, 0 < specialDenom (timeParameter h) x)
    (hr : 0 < r) {z : ↥S} (hz : ∀ i, Even (z.val i))
    (hh : ∀ y, (evenGrid hm).site y = z.val → y ∈ specialDomain (-(timeParameter h)))
    (hl : ∀ y, (evenGrid hm).site y = z.val → c * r ^ (2 * Δ - 3) ≤
      imageDose u Δ (timeParameter h) (specialMap (-(timeParameter h)) y)) :
    8 * c * doseFactor ν p Δ r (m : ℝ)⁻¹ ≤ varianceScale ν (r * m) * ‖v z‖ ^ 2 := by
  rw [← varianceScale_cell_mass ν p Δ c (by positivity : 0 < (m : ℝ)) hr]
  exact mul_le_mul_of_nonneg_left (hv.dose_ge hd hreg hz hh hl)
    (varianceScale_pos ν (by positivity)).le

theorem SignalVectors.dose_scaled_le (hv : SignalVectors ν p (evenGrid hm) u Δ h L v)
    (hd : CompactDose D u) (hreg : ∀ x ∈ D, 0 < specialDenom (timeParameter h) x)
    (hr : 0 < r) (hc : 0 ≤ c)
    (hu : ∀ x, imageDose u Δ (timeParameter h) x ≤ c * r ^ (2 * Δ - 3))
    (z : ↥S) :
    varianceScale ν (r * m) * ‖v z‖ ^ 2 ≤ 8 * c * doseFactor ν p Δ r (m : ℝ)⁻¹ := by
  rw [← varianceScale_cell_mass ν p Δ c (by positivity : 0 < (m : ℝ)) hr]
  refine mul_le_mul_of_nonneg_left ?_ (varianceScale_pos ν (by positivity)).le
  by_cases hz : v z = 0
  · rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity
  obtain ⟨x, _, he⟩ := hv.exists_point hz
  have hvol : volume {y | (evenGrid hm).site y = z.val} = ENNReal.ofReal (2 / (m : ℝ)) ^ 3 :=
    even_fiber_volume (fun i => he ▸ evenGrid_even hm _ i)
  refine (hv.norm_sq_le_volume hd hreg (by positivity) hu z
    (by rw [hvol]; finiteness)).trans_eq ?_
  rw [measureReal_def, hvol, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]

end UniqueCFT.Observation.Spin
end
