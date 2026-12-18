module

public import StressTensor.Affine.Actual
public import StressTensor.Affine.Exchange.Uniform
public import StressTensor.Affine.Forecast
public import StressTensor.Affine.Window
public import StressTensor.Affine.Character
public import StressTensor.Bump.Main

/-! The power-width lattice cell and the two uniform exterior estimates
of unit (3)–(4). The exponents are chosen before the matrix, the scalar
stress test or the two fit probes. The unweighted statements do not
require a continuum field law. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Mirror (Q)
open StressTensor.Unit (Regime)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {η κ l ω δ τ : ℝ}

structure Uniform (ν : CriticalState) (η κ : ℝ) : Prop where
  spatial : 0 < η
  translation : 0 < κ
  bounded : ∀ (A : Tensor) (ρ : RealTest), (∀ p ∈ tsupport ⇑ρ, ‖p‖ < 1/8) →
    BoundedCut ν ρ A κ
  compare : ∀ (A : Tensor) (ρ : RealTest), (∀ p ∈ tsupport ⇑ρ, ‖p‖ < 1/8) →
    CutComparison ν ρ A η κ

theorem uniform (ν : CriticalState) : ∃ η κ : ℝ, Uniform ν η κ := by
  obtain ⟨η,κ,hη,hκ,h⟩ := Exchange.uniform ν
  refine ⟨η,κ,hη,hκ,fun A ρ hi => ?_,fun A ρ hi => ?_⟩
  · exact ((h A ρ hi).bounded hη hκ
      (rough ρ (mass_bound ν A) (crop_bound ν A))).cut (crop_bound ν A)
  exact cut_comparison (crop_bound ν A) (h A ρ hi)

theorem bump_bound (ν : CriticalState) (A : Tensor) :
    ∃ κ : ℝ, 0 < κ ∧ BoundedCut ν (Bump.φ 1) A κ := by
  obtain ⟨η,κ,h⟩ := uniform ν
  exact ⟨κ,h.translation,h.bounded A _ Bump.phi_inner⟩

theorem Uniform.window (h : Uniform ν η κ) (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (ρ : RealTest) (A : Tensor) {m : ℕ} (f : Fin m → RealTest)
    (hi : ∀ p ∈ tsupport ⇑ρ, ‖p‖ < 1/8) (hf : IsCompactFamily f)
    (ho : ∀ i, ∀ y ∈ tsupport ⇑(f i), 1/2 < ‖y‖) :
    WindowComparison (X ν z ρ f A) η κ :=
  (h.compare A ρ hi).window hl hi hf ho

/-- Pointwise absolute value bounds almost surely, uniformly over the
choice of the second macroscopic scale and exterior shell radius. -/
def PowerBounds (ν : CriticalState) (l ω τ : ℝ) : Prop :=
  ∀ (A : Tensor) (ρ : RealTest), (∀ p ∈ tsupport ⇑ρ, ‖p‖ < 1/8) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop, ∀ S : ℝ, R ≤ S → S ≤ 2*R →
      ∀ t : ℝ, R/2 ≤ t → ∀ᵐ σ ∂ν.val.toMeasure,
        |Q ν t (windowSource ν ρ A l ω R R) σ| ≤ C ∧
        |Q ν t (windowSource ν ρ A l ω R S - windowSource ν ρ A l ω R R) σ|
          ≤ C * R^(-τ)

theorem Uniform.power (h : Uniform ν η κ) (hr : Regime l ω δ τ)
    (hτ : τ ≤ l*η) (ht : τ ≤ (1-l)*κ - 4*l) : PowerBounds ν l ω τ := by
  intro A ρ hi
  obtain ⟨B,hB,hb⟩ := (h.bounded A ρ hi).forecast hr h.translation ht
  obtain ⟨C,_,hc⟩ := (h.compare A ρ hi).forecast_change hr h.spatial h.translation hτ ht
  refine ⟨max B C,hB.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hb,hc,eventually_gt_atTop 0] with R hf hg hp S hS hS' t ht'
  filter_upwards [hf t ht', hg S hS hS' t ht'] with σ he hu
  exact ⟨he.trans (le_max_left _ _),hu.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

theorem exists_power (ν : CriticalState) (hδ : 0 < δ) :
    ∃ l ω τ : ℝ, Regime l ω δ τ ∧ ω < δ / (2 * (3 + δ)) ∧
      (∀ A, (profile ν l ω A).Size ν l ω) ∧ PowerBounds ν l ω τ := by
  obtain ⟨η,κ,h⟩ := uniform ν
  obtain ⟨l,ω,τ,hr,hw,ht,hk⟩ := Unit.exists_regime hδ h.translation h.spatial
  exact ⟨l,ω,τ,hr,hw,fun A => actual_size ν A hr,h.power hr ht.le hk.le⟩

end StressTensor.Affine
end
