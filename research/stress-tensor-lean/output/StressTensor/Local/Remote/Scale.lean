module
public import StressTensor.Local.Remote.Basic
import UniqueCFT.Lattice.TwoPoint.Power

/-! Axial two-point normalization along independent detector and
macroscopic lattice scales, without a choice of amplitude. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Remote

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (axialCorrelation)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ δ : ℝ} {R : ℕ → ℝ} {s : ℕ → ℕ}

theorem tendsto_axial (h : IsMagneticCFTLimit ν z μ W Δ)
    (hR : Tendsto R atTop atTop)
    (hratio : Tendsto (fun n => (s n : ℝ) / R n) atTop (𝓝 δ)) (hδ : 0 < δ) :
    Tendsto (fun n => (z (R n)⁻¹ : ℝ) * Real.sqrt (axialCorrelation ν (s n)))
      atTop (𝓝 (Real.sqrt (δ ^ (-2 * Δ)))) := by
  let a (n : ℕ) := (max (R n) 1)⁻¹
  have he : ∀ᶠ n in atTop, (R n)⁻¹ = a n :=
    (hR.eventually (eventually_ge_atTop 1)).mono fun n hn => by simp only [a,max_eq_left hn]
  have ha : IsVanishingMesh a :=
    ⟨fun n => by unfold a; positivity, (tendsto_inv_atTop_zero.comp hR).congr' he⟩
  have hu : Tendsto (fun n => latticePoint (a n) (Pi.single 0 (s n : ℤ)))
      atTop (𝓝 (Pi.single 0 δ : Point 2)) := by
    apply tendsto_pi_nhds.mpr
    intro d
    by_cases hd : d = 0
    · rw [hd, Pi.single_eq_same]
      refine hratio.congr' ?_
      filter_upwards [he] with n hn
      simp [latticePoint, ← hn, div_eq_inv_mul]
    simp [hd,latticePoint]
  obtain ⟨_,K,hK,_,hunit⟩ := h.2.2.1
  have hne : (0 : Point 2) ≠ Pi.single 0 δ := by
    intro hx
    have e := congrFun hx 0
    simp [hδ.ne] at e
  have hd : radius (0 - (Pi.single 0 δ : Point 2)) = δ := by
    simpa [radius] using TwoPoint.radius_axis hδ
  have ht := (pair_along h.1.1 h.2.1.nonzero hK ha hne.symm hu).sqrt
  rw [hunit _ _ hne, hd] at ht
  refine ht.congr' ?_
  filter_upwards [he] with n hn
  rw [hn,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (z (a n)).property.le]
  rfl

def scale (ν : CriticalState) (z : ℝ → NormalizationFactor) (R : ℝ) (s : ℕ) :=
  ((s:ℝ) / R)^3 * ((z R⁻¹ : ℝ) * Real.sqrt (axialCorrelation ν s))

def factor (δ Δ : ℝ) := δ^3 * Real.sqrt (δ ^ (-2 * Δ))

theorem tendsto_scale (h : IsMagneticCFTLimit ν z μ W Δ)
    (hR : Tendsto R atTop atTop)
    (hratio : Tendsto (fun n => (s n : ℝ) / R n) atTop (𝓝 δ)) (hδ : 0 < δ) :
    Tendsto (fun n => scale ν z (R n) (s n)) atTop (𝓝 (factor δ Δ)) :=
  (hratio.pow 3).mul (tendsto_axial h hR hratio hδ)

theorem coefficient (ν : CriticalState) (z : ℝ → NormalizationFactor) (R : ℝ) (s : ℕ)
    (i : Site) (u : ℝ) :
    Real.sqrt ((s:ℝ)^3) * ((z R⁻¹ : ℝ) * (R⁻¹)^3 * u / Affine.strength ν s i) =
      scale ν z R s * u := by
  rw [Fourier.amplitude_unit ν i, div_inv_eq_mul, scale, div_eq_mul_inv]
  linear_combination (z R⁻¹ : ℝ) * (R⁻¹)^3 * u * Real.sqrt (axialCorrelation ν s) *
    Real.sq_sqrt (show 0 ≤ (s:ℝ)^3 by positivity)

end StressTensor.Local.Remote
end
