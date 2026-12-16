module

public import UniqueCFT.Conformal.ObservationBoundRangeScale
import Mathlib.Tactic.Ring

/-!
Sitewise dose bounds in susceptibility units. Upper bounds only require
the dose on the active part of the site's fiber. Lower bounds require
coverage of the entire cell in physical image coordinates.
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


variable {m : ℕ} {hm : 0 < m} {c r R : ℝ}

theorem CompactDose.indicator (hd : CompactDose D u) {A : Set (Point 2)}
    (hA : MeasurableSet A) : CompactDose D (A.indicator u) := by
  obtain ⟨C, hC⟩ := hd.bounded
  refine ⟨hd.compact, hd.measurable.indicator hA, ⟨C, ?_⟩, ?_⟩
  · intro x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]; exact hC x
    · rw [Set.indicator_of_notMem hx, abs_zero]; exact (abs_nonneg _).trans (hC x)
  · intro x hx
    exact Set.indicator_apply_eq_zero.mpr (fun _ => hd.outside x hx)

theorem SignalVectors.norm_sq_le_fiber (hv : SignalVectors ν p P u Δ h L v)
    (hd : CompactDose D u) (hreg : ∀ x ∈ D, 0 < specialDenom (timeParameter h) x)
    {K : ℝ} (hK : 0 ≤ K) (z : ↥S)
    (hw : ∀ x, u x ≠ 0 → P.site (specialMap (timeParameter h) x) = z.val →
      imageDose u Δ (timeParameter h) x ≤ K)
    (hvol : volume {y | P.site y = z.val} ≠ ⊤) :
    ‖v z‖ ^ 2 ≤ (normalization ν p a)⁻¹ ^ 2 *
      (volume.real {y | P.site y = z.val} * K) := by
  rw [hv.norm_sq_eq_imageDose hd hreg z]
  let A := specialDomain (-(timeParameter h)) ∩ {y | P.site y = z.val}
  have hA : MeasurableSet A := (measurableSet_specialDomain _).inter
    (P.measurable (measurableSet_singleton _))
  have h₀ : IsFiniteMeasure (volume.restrict A) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact (measure_mono Set.inter_subset_right).trans_lt (lt_top_iff_ne_top.mpr hvol)
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => hd.imageDose_nonneg hreg Δ _)
    (integrable_const (μ := volume.restrict A) K) ?_).trans ?_
  · filter_upwards [ae_restrict_mem hA] with y hy
    by_cases hz : u (specialMap (-(timeParameter h)) y) = 0
    · simpa [imageDose, hz] using hK
    · apply hw _ hz
      have hi := specialMap_neg_specialMap (show 0 < specialDenom (-(timeParameter h)) y from hy.1)
      rw [neg_neg] at hi
      rw [hi]
      exact hy.2
  · rw [setIntegral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (measureReal_mono Set.inter_subset_right hvol) hK

theorem SignalVectors.dose_scaled_upper (hv : SignalVectors ν p (evenGrid hm) u Δ h L v)
    (hd : CompactDose D u) (hD : ∀ x ∈ D, ‖x‖ ≤ R) (hR : 0 ≤ R) (hh : |h| * R ≤ 1 / 8)
    (hΔ : 0 ≤ Δ) (hΔ' : Δ ≤ 3 / 2) (hr : 0 < r) (hc : 0 ≤ c)
    (z : ↥S) (hu : ∀ x, u x ≠ 0 → (evenGrid hm).site (specialMap (timeParameter h) x) = z.val →
      u x ^ 2 ≤ c * r ^ (2 * Δ - 3)) :
    varianceScale ν (r * m) * ‖v z‖ ^ 2 ≤ 64 * c * doseFactor ν p Δ r (m : ℝ)⁻¹ := by
  have hden := fun x hx => time_denominator_bounds hR hh (hD x hx)
  have hreg : ∀ x ∈ D, 0 < specialDenom (timeParameter h) x :=
    fun x hx => lt_of_lt_of_le (by norm_num) (hden _ hx).1
  rw [show 64 * c = 8 * (8 * c) by ring,
    ← varianceScale_cell_mass ν p Δ (8 * c) (by positivity : 0 < (m : ℝ)) hr]
  refine mul_le_mul_of_nonneg_left ?_ (varianceScale_pos ν (by positivity)).le
  by_cases hz : v z = 0
  · rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity
  obtain ⟨x, _, he⟩ := hv.exists_point hz
  have hvol : volume {y | (evenGrid hm).site y = z.val} = ENNReal.ofReal (2 / (m : ℝ)) ^ 3 :=
    even_fiber_volume (fun i => he ▸ evenGrid_even hm _ i)
  refine (hv.norm_sq_le_fiber hd hreg (K := 8 * c * r ^ (2 * Δ - 3)) (by positivity)
    z ?_ (by rw [hvol]; finiteness)).trans_eq ?_
  · intro x hx he
    obtain ⟨hl, hu'⟩ := hden x (by_contra fun hn => hx (hd.outside _ hn))
    refine (imageDose_bounds hΔ hΔ' hl hu').2.trans ?_
    rw [mul_assoc (8 : ℝ) c]
    exact mul_le_mul_of_nonneg_left (hu x hx he) (by norm_num)
  · rw [measureReal_def, hvol, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]

theorem SignalVectors.dose_scaled_lower (hv : SignalVectors ν p (evenGrid hm) u Δ h L v)
    (hd : CompactDose D u) (hD : ∀ x ∈ D, ‖x‖ ≤ R) (hR : 0 ≤ R) (hh : |h| * R ≤ 1 / 8)
    (hΔ : 0 ≤ Δ) (hΔ' : Δ ≤ 3 / 2) (hr : 0 < r) (hc : 0 < c)
    {z : ↥S} (hz : ∀ i, Even (z.val i))
    (hu : ∀ y, (evenGrid hm).site y = z.val → ∃ x,
      specialMap (timeParameter h) x = y ∧ c * r ^ (2 * Δ - 3) ≤ u x ^ 2) :
    c * doseFactor ν p Δ r (m : ℝ)⁻¹ ≤ varianceScale ν (r * m) * ‖v z‖ ^ 2 := by
  have hden := fun x hx => time_denominator_bounds hR hh (hD x hx)
  have hreg : ∀ x ∈ D, 0 < specialDenom (timeParameter h) x :=
    fun x hx => lt_of_lt_of_le (by norm_num) (hden _ hx).1
  have hmem (x : Point 2) (hx : c * r ^ (2 * Δ - 3) ≤ u x ^ 2) : x ∈ D := by
    by_contra hn
    rw [hd.outside x hn, zero_pow (by decide : 2 ≠ 0)] at hx
    exact (show 0 < c * r ^ (2 * Δ - 3) by positivity).not_ge hx
  refine (show c * _ = 8 * (c / 8) * doseFactor ν p Δ r (m : ℝ)⁻¹ by ring).trans_le
    (hv.dose_scaled_ge hd hreg hr hz ?_ ?_)
  · intro y hy
    obtain ⟨x, rfl, hx⟩ := hu y hy
    rw [← specialMap_image]
    exact ⟨x, hreg x (hmem x hx), rfl⟩
  · intro y hy
    obtain ⟨x, rfl, hx⟩ := hu y hy
    rw [specialMap_neg_specialMap (hreg _ (hmem x hx))]
    obtain ⟨hl, hu'⟩ := hden x (hmem x hx)
    refine le_trans ?_ (imageDose_bounds hΔ hΔ' hl hu').1
    linarith only [hx]


end UniqueCFT.Observation.Spin
end
