module

public import UniqueCFT.Lattice.Strip.Critical
public import UniqueCFT.Entropy.Strip.Offset
public import UniqueCFT.Model.OrbitLaw
public import UniqueCFT.Limit.OrbitFixed

/-!
# The strip rate as a reading of a magnetic tangent

The lattice input is the entropy of the zero-time plane. The
finite-window comparison is needed only for fixed physical dimensions.
It is separate from the theorem about the moving width and the identity
relating two choices of scale.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Filter Set
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {i : FieldLaw → ℝ → ℝ} {w s : ℝ}

/-- A rate is read from the lattice on each actual tangent, without
choosing a subsequence depending on the width. -/
def HasStripReading (ν : CriticalState) (p : NormalizationTest) (i : FieldLaw → ℝ → ℝ) : Prop :=
  ∀ ⦃a : ℕ → ℝ⦄ ⦃μ : FieldLaw⦄, IsSubsequentialScalingLimit ν p a μ →
    ∀ ⦃w : ℝ⦄, 0 < w →
      Tendsto (fun n => (a n)⁻¹ * stripGap (planeEntropy ν) ((a n)⁻¹*w)) atTop (𝓝 (i μ w))

/-- The transfer input consists only of fixed rectangles separated
by a strictly positive distance. -/
def ReadsRectangles (ν : CriticalState) (p : NormalizationTest)
    (J : FieldLaw → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃a : ℕ → ℝ⦄ ⦃μ : FieldLaw⦄, IsSubsequentialScalingLimit ν p a μ →
    FixedRectangles (planeEntropy ν) (J μ) (fun n => (a n)⁻¹)

theorem inverse_mesh_atTop (ha : IsVanishingMesh a) :
    Tendsto (fun n => (a n)⁻¹) atTop atTop :=
  tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨ha.2, Eventually.of_forall ha.1⟩)

theorem ReadsRectangles.stripReading {J : FieldLaw → ℝ → ℝ → ℝ → ℝ}
    (h : ReadsRectangles ν p J)
    (hl : ∀ η ∈ magneticLimitSet ν p, ∃ A, RectangleLaw (J η) A) :
    HasStripReading ν p (fun η => rectangleRate (J η)) := by
  obtain ⟨C, d, hC, hd, hdom⟩ := exists_planeRectangleDomination ν
  intro a μ ht w hw
  obtain ⟨A, hJ⟩ := hl μ ⟨a, ht⟩
  exact (planeStripEntropy ν).tendsto_width (planeBufferedExterior ν hC.le hd hdom)
    (planeSeparatedStrips ν hd hdom) (stripPartition_of_domination ν hC.le hdom)
    (regionEntropy_exteriorMonotone (planeLaw ν)) hC.le (inverse_mesh_atTop ht.1) hw
    hJ.bounds.2 hJ.bounds.1 (h ht)

namespace HasStripReading

/-- Moving real widths are handled by the strip estimates on the lattice. -/
theorem moving (h : HasStripReading ν p i) (ht : IsSubsequentialScalingLimit ν p a μ)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 w)) (hw : 0 < w) :
    Tendsto (fun n => (a n)⁻¹ * stripGap (planeEntropy ν) ((a n)⁻¹*r n))
      atTop (𝓝 (i μ w)) := by
  obtain ⟨C, d, hC, hd, hdom⟩ := exists_planeRectangleDomination ν
  have hN := inverse_mesh_atTop ht.1
  apply (h ht hw).congr_dist
  have hv := (hr.const_sub w).abs.const_mul (4*C/(w/2)^2)
  rw [sub_self, abs_zero, mul_zero] at hv
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hv
  filter_upwards [(hN.atTop_mul_const (half_pos (half_pos hw))).eventually (eventually_ge_atTop d),
    hr.eventually_const_lt (half_lt_self hw)] with n hn hn'
  rw [Real.dist_eq]
  exact (planeStripEntropy ν).width_stability (planeBufferedExterior ν hC.le hd hdom)
    (planeSeparatedStrips ν hd hdom) (inv_pos.mpr (ht.1.1 n)) (half_pos hw) hn
    (half_le_self hw.le) hn'.le

theorem continuous (h : HasStripReading ν p i) (hw : 0 < w) :
    ContinuousOn (fun μ => i μ w) (magneticLimitSet ν p) :=
  continuousOn_magneticLimitSet_of_mesh
    (g := fun a => a⁻¹ * stripGap (planeEntropy ν) (a⁻¹*w)) (fun ht => h ht hw)

/-- The time shift of a limit law and the change of physical width
represent the very same rectangle rate. -/
theorem transport (h : HasStripReading ν p i) (ht : IsSubsequentialScalingLimit ν p a μ)
    (hs : 0 < s) (hw : 0 < w) :
    i (transportLaw p μ s hs) w = s⁻¹ * i μ (s⁻¹*w) := by
  have h₁ := h (transport_const ht hs) hw
  have h₂ := (h ht (mul_pos (inv_pos.mpr hs) hw)).const_mul s⁻¹
  apply tendsto_nhds_unique h₁
  refine h₂.congr (fun n => ?_)
  rw [mul_inv_rev, mul_comm (a n)⁻¹ s⁻¹, mul_assoc s⁻¹, mul_left_comm (a n)⁻¹ s⁻¹]
  simp only [mul_assoc]

theorem fixed (h : HasStripReading ν p i) (ht : IsSubsequentialScalingLimit ν p a μ)
    {Δ : ℝ} (hs : IsScaleCovariant μ Δ) (hw : 0 < w) :
    i μ w = i μ 1 / w := by
  have hfix := (fixed_iff_scale_covariant (ν := ν) ht).mpr ⟨Δ, hs⟩
  have he := h.transport ht hw hw
  rw [hfix _ hw, inv_mul_cancel₀ hw.ne', mul_comm, ← div_eq_mul_inv] at he
  exact he

theorem uniform (h : HasStripReading ν p i) :
    ∃ B : ℝ, 0 < B ∧ ∀ μ ∈ magneticLimitSet ν p, ∀ w, 0 < w → 0 ≤ i μ w ∧ w * i μ w ≤ B := by
  obtain ⟨B, hB, hb⟩ := planeStripGap_uniform ν
  refine ⟨B, hB, ?_⟩
  rintro η ⟨a, ht⟩ w hw
  have hh := h ht hw
  constructor
  · exact ge_of_tendsto hh (Eventually.of_forall fun n =>
      mul_nonneg (inv_pos.mpr (ht.1.1 n)).le
        (planeStripGap_nonneg ν (mul_pos (inv_pos.mpr (ht.1.1 n)) hw)))
  · apply le_of_tendsto (hh.const_mul w)
    apply Eventually.of_forall
    intro n
    rw [← mul_assoc, mul_comm w]
    exact hb _ (mul_pos (inv_pos.mpr (ht.1.1 n)) hw)

end HasStripReading
end UniqueCFT
end
