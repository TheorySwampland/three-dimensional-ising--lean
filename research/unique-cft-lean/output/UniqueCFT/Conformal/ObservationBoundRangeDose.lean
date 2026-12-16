module

public import UniqueCFT.Conformal.ObservationBoundRange
public import UniqueCFT.Conformal.ObservationBoundSignalWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
A lower bound for a reporting cell uses the full inverse image of that
cell. Unreported or partially masked cells require no positive lower bound.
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

theorem CompactDose.measurable_imageDose (hd : CompactDose D u)
    (Δ : ℝ) (b : Point 2) : Measurable (imageDose u Δ b) := by
  have hu := hd.measurable
  unfold imageDose specialDenom sqLength dotProduct
  fun_prop

theorem SignalVectors.norm_sq_ge_volume (hv : SignalVectors ν p P u Δ h L v)
    (hd : CompactDose D u) (hreg : ∀ x ∈ D, 0 < specialDenom (timeParameter h) x)
    {z : ↥S} {c : ℝ}
    (hvol : volume {y | P.site y = z.val} ≠ ⊤)
    (hh : ∀ y, P.site y = z.val → y ∈ specialDomain (-(timeParameter h)))
    (hl : ∀ y, P.site y = z.val →
      c ≤ imageDose u Δ (timeParameter h) (specialMap (-(timeParameter h)) y)) :
    (normalization ν p a)⁻¹ ^ 2 * (volume.real {y | P.site y = z.val} * c) ≤ ‖v z‖ ^ 2 := by
  rw [hv.norm_sq_eq_imageDose hd hreg z, Set.inter_eq_self_of_subset_right
    (show {y | P.site y = z.val} ⊆ specialDomain (-(timeParameter h)) from fun y hy => hh y hy)]
  let B := {y | P.site y = z.val}
  let f := imageDose u Δ (timeParameter h) ∘ specialMap (-(timeParameter h))
  have hB : MeasurableSet B := P.measurable (measurableSet_singleton _)
  have : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hvol⟩
  have hm : Measurable f := (hd.measurable_imageDose _ _).comp (by
    unfold specialMap specialDenom sqLength dotProduct
    fun_prop)
  obtain ⟨K, _, hK⟩ := hd.imageDose_bound hreg Δ
  have hi : Integrable f (volume.restrict B) := by
    apply Integrable.of_bound hm.aestronglyMeasurable K
    refine Eventually.of_forall fun y => ?_
    exact (Real.norm_of_nonneg (hd.imageDose_nonneg hreg Δ
      (specialMap (-(timeParameter h)) y))).trans_le (hK _)
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have he := integral_mono_ae (integrable_const c) hi
    ((ae_restrict_mem hB).mono (fun y hy => hl y hy))
  simpa only [f, B, Function.comp_apply, integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul] using he

variable {m : ℕ} {hm : 0 < m}

/-- Recover the exact mass of an arbitrary all-even cell. -/
theorem even_fiber_volume {z : Site} (hz : ∀ i, Even (z i)) :
    volume {y | (evenGrid hm).site y = z} = ENNReal.ofReal (2 / (m : ℝ)) ^ 3 := by
  choose k hk using hz
  have he : z = Tiling.evenIndex k := by
    funext i
    exact (hk i).trans (two_mul _).symm
  rw [he, volume_evenGrid_fiber]

/-- Density per active cell in lattice volume units. -/
theorem SignalVectors.dose_ge (hv : SignalVectors ν p (evenGrid hm) u Δ h L v)
    (hd : CompactDose D u) (hreg : ∀ x ∈ D, 0 < specialDenom (timeParameter h) x)
    {z : ↥S} (hz : ∀ i, Even (z.val i)) {c : ℝ}
    (hh : ∀ y, (evenGrid hm).site y = z.val → y ∈ specialDomain (-(timeParameter h)))
    (hl : ∀ y, (evenGrid hm).site y = z.val →
      c ≤ imageDose u Δ (timeParameter h) (specialMap (-(timeParameter h)) y)) :
    (normalization ν p (m : ℝ)⁻¹)⁻¹ ^ 2 * ((2 / (m : ℝ)) ^ 3 * c) ≤ ‖v z‖ ^ 2 := by
  have he := even_fiber_volume (hm := hm) hz
  have hvol : volume {y | (evenGrid hm).site y = z.val} ≠ ⊤ := by rw [he]; finiteness
  refine le_trans (le_of_eq ?_) (hv.norm_sq_ge_volume hd hreg hvol hh hl)
  rw [measureReal_def, he, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]

/-- In physical coordinates the squared readout transforms with exponent
three minus twice the field dimension. -/
theorem imageDose_eq {b x : Point 2} (hx : 0 < specialDenom b x) :
    imageDose u Δ b x = u x ^ 2 * specialDenom b x ^ (3 - 2 * Δ) := by
  rw [imageDose, mul_pow, mul_assoc, ← Real.rpow_mul_natCast hx.le,
    ← Real.rpow_natCast (specialDenom b x) 3, ← Real.rpow_add hx]
  push_cast
  ring_nf

theorem imageDose_bounds {b x : Point 2}
    (hΔ : 0 ≤ Δ) (hΔ' : Δ ≤ 3 / 2) (h₁ : 1 / 2 ≤ specialDenom b x)
    (h₂ : specialDenom b x ≤ 2) :
    u x ^ 2 / 8 ≤ imageDose u Δ b x ∧ imageDose u Δ b x ≤ 8 * u x ^ 2 := by
  have hd : 0 < specialDenom b x := by linarith
  have h0 : 0 ≤ 3 - 2 * Δ := by linarith
  have h3 : 3 - 2 * Δ ≤ ((3 : ℕ) : ℝ) := by push_cast; linarith
  have hl : (1 : ℝ) / 8 ≤ specialDenom b x ^ (3 - 2 * Δ) := by
    calc
      _ = (1 / 2 : ℝ) ^ ((3 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_num
      _ ≤ (1 / 2 : ℝ) ^ (3 - 2 * Δ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h3
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) h₁ h0
  have hu : specialDenom b x ^ (3 - 2 * Δ) ≤ 8 := by
    refine (Real.rpow_le_rpow hd.le h₂ h0).trans ?_
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h3).trans ?_
    rw [Real.rpow_natCast]
    norm_num
  rw [imageDose_eq hd]
  constructor
  · exact (show _ = u x ^ 2 * (1 / 8 : ℝ) by ring).trans_le
      (mul_le_mul_of_nonneg_left hl (sq_nonneg _))
  · exact (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans_eq (mul_comm _ _)

end UniqueCFT.Observation.Spin
end
