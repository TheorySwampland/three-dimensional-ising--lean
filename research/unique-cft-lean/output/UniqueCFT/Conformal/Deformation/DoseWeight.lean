module

public import UniqueCFT.Conformal.Deformation.Dose
public import UniqueCFT.Conformal.Deformation.PatchImage

/-! Magnetic amplitudes in the rescaled patch. Both endpoints use one
dose, possibly restricted by a fixed observation mask. The cost already
controlling the map change also bounds the amplitude change. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open Tiling QFTInfra.Foundation QFTModel.Ising3D MeasureTheory Set

/-- The factor left after moving the scaling dimension into the spin
normalization. The exponent 3/2 is the square root of the Jacobian. -/
def amplitude (r Δ : ℝ) (dose : Space → ℝ) (z b c x₀ : Space)
    (φ : Space → ℝ) (x : Space) : ℝ :=
  dose (x₀ + r • x) * r ^ (3/2 - Δ) * patchWeight Δ z b c φ (x₀ + r • x)

/-- A local bound in physical coordinates. No regularity of the mask is
needed for this bound. -/
def DoseBound (r Δ : ℝ) (dose : Space → ℝ) (w : ℝ) (x₀ : Space) : Prop :=
  ∀ x, ‖x - x₀‖ ≤ 4 * w → |dose x * r ^ (3/2 - Δ)| ≤ 4

variable {R w r B Δ : ℝ} {b c z x x₀ : Space} {φ ψ dose : Space → ℝ}

theorem amplitude_measurable (r Δ : ℝ) (hd : Measurable dose)
    (z b c x₀ : Space) (hφ : Measurable φ) :
    Measurable (amplitude r Δ dose z b c x₀ φ) :=
  ((scaledWeight_measurable r x₀ hd).mul_const _).mul
    (scaledWeight_measurable r x₀ (patchWeight_measurable Δ z b c hφ))

theorem amplitude_scale (hr : 0 < r) (Δ : ℝ) (dose : Space → ℝ)
    (z b c x₀ : Space) (φ : Space → ℝ) (x : Space) :
    r ^ Δ * amplitude r Δ dose z b c x₀ φ x =
      r ^ (3/2 : ℝ) * dose (x₀ + r • x) * patchWeight Δ z b c φ (x₀ + r • x) := by
  have he : r ^ (3/2 : ℝ) = r ^ Δ * r ^ (3/2 - Δ) := by
    rw [← Real.rpow_add hr, add_sub_cancel]
  rw [he, amplitude]
  ring

theorem DoseBound.indicator (hd : DoseBound r Δ dose w x₀) (s : Set Space) :
    DoseBound r Δ (s.indicator dose) w x₀ := by
  intro x hx
  by_cases hs : x ∈ s
  · rw [indicator_of_mem hs]
    exact hd x hx
  · rw [indicator_of_notMem hs, zero_mul, abs_zero]
    norm_num

theorem DoseBound.mul (hd : DoseBound r Δ dose w x₀) {m : Space → ℝ}
    (hm : ∀ x, |m x| ≤ 1) : DoseBound r Δ (fun x => m x * dose x) w x₀ := by
  intro x hx
  rw [mul_assoc, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hm x)).trans (hd x hx)

theorem global_doseBound {N K k : ℕ} {p : Position} (hN : 0 < N) (hk : 8 ≤ k)
    (hlo : 1/2 ≤ Δ) (hhi : Δ ≤ 3/2) (hp : p ∈ grid (k * N) K) :
    DoseBound (width N p.1) Δ (layerDose N K Δ) (width (k * N) p.1)
      (patchCenter (k * N) p) := by
  intro x hx
  obtain ⟨ha, hb⟩ := layerDose_on_patch hN hk hlo hhi hp hx
  exact (abs_of_nonneg ha).le.trans hb

/-- Zero extension outside the chart makes the dose bound valid for
every center and width used by the local partition. -/
theorem local_doseBound {ν : CriticalState} {q : NormalizationTest}
    {μ : FieldLaw} {f : RealTest} {s : Scale} {G : Spin.AlignedGrid ν q μ Δ f s}
    (hg : G.ChartBounds) (hlo : 1/2 ≤ Δ) (hhi : Δ ≤ 3/2)
    (p : G.CellIndex) (w : ℝ) (x₀ : Space) :
    DoseBound (G.chartWidth p) Δ ((G.chartWindow p).indicator G.dose) w x₀ := by
  intro x _
  by_cases hx : x ∈ G.chartWindow p
  · rw [indicator_of_mem hx]
    have hw := mul_nonneg (Nat.cast_nonneg (α := ℝ) G.M) (G.chartWidth_pos p).le
    have h : ‖x - G.centerAt p‖ ≤ G.M * G.chartWidth p := by
      apply (pi_norm_le_iff_of_nonneg hw).mpr
      intro i
      rw [Real.norm_eq_abs]
      exact hx i
    obtain ⟨ha, hb⟩ := chart_dose_bound hg hlo hhi p (by linarith only [hw, h] :
      ‖x - G.centerAt p‖ ≤ 2 * (G.M * G.chartWidth p))
    exact (abs_of_nonneg ha).le.trans hb
  · rw [indicator_of_notMem hx, zero_mul, abs_zero]
    norm_num

namespace PatchStep

variable (h : PatchStep R w B z b c x₀ φ ψ)
include h

theorem amplitude_eq (hr : w ≤ r) (hx : w / r ≤ ‖x‖) (Δ : ℝ) (dose : Space → ℝ) :
    amplitude r Δ dose z b c x₀ φ x = amplitude r Δ dose z b c x₀ ψ x := by
  simp only [amplitude, patchWeight, h.same hr hx]

theorem amplitudes (hr : w ≤ r) (hlo : 0 ≤ Δ) (hhi : Δ ≤ 1)
    (hd : DoseBound r Δ dose w x₀) (hx : x ∈ patchDomain w r) :
    |amplitude r Δ dose z b c x₀ φ x| ≤ 8 ∧
    |amplitude r Δ dose z b c x₀ ψ x| ≤ 8 ∧
    |amplitude r Δ dose z b c x₀ φ x - amplitude r Δ dose z b c x₀ ψ x| ≤
      patchCost R w B b c := by
  have hp := patchDomain_radius (h.scale.width.trans_le hr) hx x₀
  have hd' := hd _ hp
  obtain ⟨ha, hb, _⟩ := h.weights hr hlo hhi hx
  unfold amplitude
  rw [← mul_sub]
  simp only [abs_mul (dose (x₀ + r • x) * r ^ (3/2 - Δ))]
  have h8 : (4 : ℝ) * 2 = 8 := by norm_num
  refine ⟨(mul_le_mul hd' ha (abs_nonneg _) (by norm_num)).trans_eq h8,
    (mul_le_mul hd' hb (abs_nonneg _) (by norm_num)).trans_eq h8, ?_⟩
  have hu := patchWeight_sub_le h.scale (h.domain _ hp) (h.first _ hp) (h.last _ hp) hlo hhi
  apply (mul_le_mul hd' hu (abs_nonneg _) (by norm_num)).trans
  have he := mul_le_mul_of_nonneg_right h.scale.rate_le (norm_nonneg (b - c))
  have hn := mul_nonneg h.scale.radius_pos.le (norm_nonneg (b - c))
  simp only [patchCost, div_eq_mul_inv] at he ⊢
  linarith only [hn, he]

theorem amplitudes_ae (hr : w ≤ r) (hlo : 0 ≤ Δ) (hhi : Δ ≤ 1)
    (hd : DoseBound r Δ dose w x₀) :
    (∀ᵐ x ∂volume.restrict (patchRegion w r), |amplitude r Δ dose z b c x₀ φ x| ≤ 8) ∧
    (∀ᵐ x ∂volume.restrict (patchRegion w r), |amplitude r Δ dose z b c x₀ ψ x| ≤ 8) ∧
    (∀ᵐ x ∂volume.restrict (patchRegion w r),
      |amplitude r Δ dose z b c x₀ φ x - amplitude r Δ dose z b c x₀ ψ x| ≤
        patchCost R w B b c) := by
  have hh := (ae_restrict_mem (μ := volume) (measurableSet_patchRegion w r)).mono
    fun _ hx => h.amplitudes hr hlo hhi hd (patch_inside h.scale.width hr (subset_closure hx))
  exact ⟨hh.mono fun _ hx => hx.1, hh.mono fun _ hx => hx.2.1, hh.mono fun _ hx => hx.2.2⟩

end PatchStep
end UniqueCFT.Observation.Deformation
end
