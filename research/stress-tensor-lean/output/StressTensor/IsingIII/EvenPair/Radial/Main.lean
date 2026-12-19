module

public import StressTensor.IsingIII.EvenPair.Radial.Level
public import StressTensor.IsingIII.EvenPair.Radial.Magnetic

/-! Single-site estimates for use at either end of a separated pair.
The true mean is removed before taking the leading magnetic component.
A centered even reading retains the full level at twice that energy. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Radial

open MeasureTheory UniqueCFT.Radial UniqueCFT.CompactBound QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open RadialSpin.Odd (magnet)
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ h u L : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {X : Point 2} {f : Ambient μ}

/-- If all lower components vanish, only the threshold component needs
to be removed. This also holds if the threshold is not an eigenvalue. -/
theorem Cutoff.edge_error (D : Cutoff hcf.1 L) (hL : 0 ≤ L)
    (hh : 0 < h) (hu : h ≤ u) (hf : f ∈ localSpace μ (insideAt X h))
    (hz : ∀ d : ℝ, 0 ≤ d → d < L → component hcf.1 d (pack hμ hcf.1 X h f) = 0) :
    ‖pack hμ hcf.1 X u f - (h/u)^L • component hcf.1 L (pack hμ hcf.1 X h f)‖ ≤
      (h/u)^(L + D.gap) * ‖f‖ := by
  have he := D.shell_error hμ hcf hh hu hf
  rw [Finset.sum_eq_single L] at he
  · exact he
  · intro d hd hn
    have hb := D.range d hd
    rw [hz d hb.1 (lt_of_le_of_ne hb.2 hn), smul_zero]
  · intro hn
    have hc : component hcf.1 L (pack hμ hcf.1 X h f) = 0 := by
      by_contra hne
      apply hn
      exact (D.mem L).mpr ⟨hL, le_rfl, _, hne, by
        simpa using component_mode hμ hcf L (pack hμ hcf.1 X h f) 1 zero_le_one⟩
    rw [hc, smul_zero]

theorem Cutoff.even_error (D : Cutoff hcf.1) (hΔ : 0 < Δ)
    (hh : 0 < h) (hu : h ≤ u) (hf : f ∈ localSpace μ (insideAt X h))
    (hf₀ : (∫ ω, f ω ∂μ.toMeasure) = 0) (he : spinLp hμ f = f) :
    ‖pack hμ hcf.1 X u f -
        (h/u)^(2*Δ) • component hcf.1 (2*Δ) (pack hμ hcf.1 X h f)‖ ≤
      (h/u)^(2*Δ + D.gap) * ‖f‖ := by
  apply D.edge_error hμ hcf (mul_nonneg zero_le_two hΔ.le) hh hu hf
  intro d hd hd'
  rcases hd.eq_or_lt with hdz | hd
  · rw [← hdz, component_zero_pack hμ hcf, hf₀, zero_smul]
  exact component_even_gap hμ hcf hd hd' _ (by rw [UniqueCFT.Radial.Even, pack_spin, he])

variable {z : ℝ → NormalizationFactor} {η : FieldLaw} {R : WightmanFamily 2}
    (H : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    {F : Ambient (Probe.law η p)}

local notation "ν₀" => IsFullScalingLimit.isSubsequentialScalingLimit (Probe.full H p) ha

include ha in
/-- The contraction on the centered space has constant one, including
at radial time zero. -/
theorem S_centered {t : ℝ} (ht : 0 ≤ t) (x : Space (Probe.law η p))
    (hx : (∫ ω, x.val ω ∂(Probe.law η p).toMeasure) = 0) :
    ‖S (Probe.scale H p) t x‖ ≤ Real.exp (-t * Δ) * ‖x‖ := by
  let hc := Probe.conformal H p
  obtain ⟨D⟩ := exists_cutoff_at ν₀ hc 0
  have hgap : ∀ d : ℝ, 0 ≤ d → 0 < d →
      (∃ v : Space (Probe.law η p), v ≠ 0 ∧ S hc.1 1 v = Real.exp (-d) • v) →
      0 + Δ ≤ d := by
    rintro d _ hd ⟨v,hv,he⟩
    rw [zero_add]
    exact le_of_not_gt fun hn => hv (mode_below_magnetic H p ha hd hn (mode_of_one ν₀ hc he))
  have he := remainder (A := S hc.1 t) (S_compact ν₀ hc.1 one_pos)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (S_selfAdjoint ν₀ hc 1))
    (fun _ _ hv h => eigen_bounds ν₀ hc hv h) ht
    (fun _ _ h => mode_of_one ν₀ hc h t ht) D.mem hgap x
  rw [Finset.sum_eq_zero, sub_zero, zero_add] at he
  · exact he
  · intro d hd
    have hb := D.range d hd
    have heq := le_antisymm hb.2 hb.1
    change _ • component hc.1 d x = 0
    rw [heq, component_zero ν₀ hc, hx, zero_smul, smul_zero]

theorem pack_centered (hh : 0 < h) (hu : h ≤ u)
    (hf : F ∈ localSpace (Probe.law η p) (insideAt X h))
    (hf₀ : (∫ ω, F ω ∂(Probe.law η p).toMeasure) = 0) :
    ‖pack ν₀ (Probe.scale H p) X u F‖ ≤ (h/u)^Δ * ‖F‖ := by
  have hu' := hh.trans_le hu
  have hq := div_pos hh hu'
  have ht := neg_nonneg.mpr (Real.log_nonpos hq.le ((div_le_one hu').mpr hu))
  have he := S_centered H p ha ht (pack ν₀ (Probe.scale H p) X h F)
    (by rwa [pack_mean])
  rw [pack_transfer ν₀ (Probe.conformal H p) hh hu hf]
  rw [neg_neg, ← Real.rpow_def_of_pos hq] at he
  exact he.trans (mul_le_mul_of_nonneg_left (pack_bound ν₀ (Probe.scale H p) X h F)
    (Real.rpow_pos_of_pos hq _).le)

theorem Cutoff.magnetic_error (D : Cutoff (Probe.scale H p) Δ)
    (hh : 0 < h) (hu : h ≤ u) (hf : F ∈ localSpace (Probe.law η p) (insideAt X h))
    (hf₀ : (∫ ω, F ω ∂(Probe.law η p).toMeasure) = 0) :
    ‖pack ν₀ (Probe.scale H p) X u F -
        (h/u)^Δ • component (Probe.scale H p) Δ (pack ν₀ (Probe.scale H p) X h F)‖ ≤
      (h/u)^(Δ + D.gap) * ‖F‖ := by
  apply D.edge_error ν₀ (Probe.conformal H p) (Probe.dimension_pos H).le hh hu hf
  intro d hd hd'
  rcases hd.eq_or_lt with hdz | hd
  · rw [← hdz, component_zero_pack ν₀ (Probe.conformal H p), hf₀, zero_smul]
  exact component_below_magnetic H p ha hd hd' _

theorem Cutoff.magnetic_scalar_error (D : Cutoff (Probe.scale H p) Δ)
    (hh : 0 < h) (hu : h ≤ u) (hf : F ∈ localSpace (Probe.law η p) (insideAt X h))
    (hf₀ : (∫ ω, F ω ∂(Probe.law η p).toMeasure) = 0) :
    ‖pack ν₀ (Probe.scale H p) X u F -
        ((h/u)^Δ * (⟪pack ν₀ (Probe.scale H p) X h F, magnet H p⟫ / ‖magnet H p‖^2)) •
          magnet H p‖ ≤ (h/u)^(Δ + D.gap) * ‖F‖ := by
  have he := D.magnetic_error H p ha hh hu hf hf₀
  rwa [component_magnetic H p ha, smul_smul] at he

end StressTensor.IsingIII.EvenPair.Radial
end
