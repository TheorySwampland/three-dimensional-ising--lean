module

public import StressTensor.Ward.Displacement
public import StressTensor.Ward.Projection
import StressTensor.Trace

/-! A criterion entirely on the lattice for the all-orders Ward law.
It compares the unaltered fixed spin template with a true displacement
of the magnetic legs at the same mesh. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {μ : FieldLaw} {ν : CriticalState} {z : ℝ → NormalizationFactor}
    {ℓ : ℝ × ℝ} {Δ : ℝ} {T : StressInsertion} {m : ℕ} {f : Fin m → RealTest}
    {v : Fin 3 → RealTest}

/-- No continuum unknown occurs in this estimate. -/
def IsLatticeBalance (ν : CriticalState) (z : ℝ → NormalizationFactor) (Δ : ℝ)
    (ℓ : ℝ × ℝ) : Prop :=
  ∀ (m : ℕ) (f : Fin m → RealTest), IsCompactFamily f →
    ∀ v : Fin 3 → RealTest, IsCompactFamily v →
      Tendsto (fun a => smearedMoment ν z ℓ a (strain v) f - sourceMoment ν z Δ a v f)
        (𝓝[>] 0) (𝓝 0)

theorem ward_iff_balance (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hT : HasSmearedLimit ν z ℓ T) :
    HasWardIdentity μ Δ T ↔ IsLatticeBalance ν z Δ ℓ := by
  have ht (m : ℕ) (f : Fin m → RealTest) (hf : IsCompactFamily f) (v : Fin 3 → RealTest)
      (hv : IsCompactFamily v) := (hT m f hf _ (strain_test hv)).sub (source_limit hl hf Δ v)
  constructor
  · intro h m f hf v hv
    have he : T.smeared m (strain v) f = response μ Δ v f := h m f hf v hv
    simpa only [he, sub_self] using ht m f hf v hv
  · intro h m f hf v hv
    exact sub_eq_zero.mp (tendsto_nhds_unique (ht m f hf v hv) (h m f hf v hv))

/-- Three independent estimates for a family of zero-gain readings.
The final estimate compares a pure scalar window only with ordinary
lattice magnetizations. -/
structure MatchesDisplacement (ν : CriticalState) (z : ℝ → NormalizationFactor) (Δ : ℝ)
    (ℓ : ℝ × ℝ) (S : ℝ → Reading) : Prop where
  linear : ∀ᶠ a in 𝓝[>] (0 : ℝ), IsLinearReading (S a)
  shear : ∀ (m : ℕ) (f : Fin m → RealTest), IsCompactFamily f →
    ∀ H : Point 2 → Tensor, IsTensorTest H → (∀ x, (H x).trace = 0) →
      Tendsto (fun a => smearedMoment ν z ℓ a H f - S a m H f)
        (𝓝[>] 0) (𝓝 0)
  displacement : ∀ (m : ℕ) (f : Fin m → RealTest), IsCompactFamily f →
    ∀ v : Fin 3 → RealTest, IsCompactFamily v →
      Tendsto (fun a => S a m (strain v) f - sourceMoment ν z 0 a v f)
        (𝓝[>] 0) (𝓝 0)
  trace : ∀ (m : ℕ) (f : Fin m → RealTest), IsCompactFamily f →
    ∀ ρ : RealTest, HasCompactSupport (ρ : Point 2 → ℝ) →
      Tendsto (fun a => S a m (fun x => ρ x • (1 : Tensor)) f +
        Δ * contact (rescaledFieldLaw ν a (z a)) ρ f) (𝓝[>] 0) (𝓝 0)

/-- Exact sign and factor of one third in the decomposition of the
microscopic discrepancy. No control at a limiting law enters its proof. -/
theorem lattice_defect (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (Δ : ℝ) (ℓ : ℝ × ℝ) {a : ℝ} (ha : 0 < a) {S : Reading} (hS : IsLinearReading S)
    (hf : IsCompactFamily f) (hv : IsCompactFamily v) :
    smearedMoment ν z ℓ a (strain v) f - sourceMoment ν z Δ a v f =
      (smearedMoment ν z ℓ a (project (strain v)) f - S m (project (strain v)) f) +
      (S m (strain v) f - sourceMoment ν z 0 a v f) -
      (1 / 3) * (S m (fun x => divergence v x • (1 : Tensor)) f +
        Δ * contact (rescaledFieldLaw ν a (z a)) (divergence v) f) := by
  have he : smearedMoment ν z ℓ a (project (strain v)) f = smearedMoment ν z ℓ a (strain v) f := by
    exact smear_traceless_part ν z ℓ a (strain v) f
  rw [he, project_strain, hS m f hf _ _ (strain_test hv) (scalar_window (div_compact hv)),
    source_gain ν z ha Δ]
  ring

theorem MatchesDisplacement.balance {S : ℝ → Reading} (h : MatchesDisplacement ν z Δ ℓ S) :
    IsLatticeBalance ν z Δ ℓ := by
  intro m f hf v hv
  have hs := h.shear m f hf _ (project_test (strain_test hv)) (project_trace _)
  have hd := h.displacement m f hf v hv
  have ht := h.trace m f hf _ (div_compact hv)
  have hh := (hs.add hd).sub (ht.const_mul (1 / 3 : ℝ))
  rw [add_zero, mul_zero, sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin, h.linear] with a ha hl
  exact (lattice_defect ν z Δ ℓ ha hl hf hv).symm

theorem MatchesDisplacement.ward {S : ℝ → Reading} (h : MatchesDisplacement ν z Δ ℓ S)
    (hl : IsFieldLimit ν (𝓝[>] 0) id z μ) (hT : HasSmearedLimit ν z ℓ T) :
    HasWardIdentity μ Δ T :=
  (ward_iff_balance hl hT).mpr h.balance

end StressTensor.Ward
end
