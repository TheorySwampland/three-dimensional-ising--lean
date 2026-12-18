module

public import StressTensor.Ward.Criterion
public import StressTensor.Ward.Estimate
import StressTensor.Template

/-! The actual displacement at a finite mesh is a sum of shear, rotation,
dilation, rigid translation and two higher-order terms. The last two are
tested by their sizes and parity, independently of the specific velocity.
The affine contributions are kept signed when summing over cells. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {μ : FieldLaw} {T : StressInsertion} {Δ a : ℝ}
    {m : ℕ} {f : Fin m → RealTest}

namespace Experiment

variable (P : Experiment) (ν : CriticalState)

def shear (a : ℝ) (H : Point 2 → Tensor) : ℝ :=
  P.total ν fun i => affine (P.center i) (H (latticePoint a (P.center i)))

def based (U : Site → Variation) : ℝ := P.total ν (U ∘ P.center)

theorem expansion (ha : 0 < a) (hp : Valid P z a f) (w : ℝ) (v : Fin 3 → RealTest) :
    sourceMoment ν z w a v f =
      P.shear ν a (project (strain v)) + P.shear ν a (rotation v) +
      P.based ν (dilation a w v) + P.based ν (rigid a v) +
      P.based ν (quadratic a w v) + P.based ν (remainder a w v) := by
  rw [← P.displacement ν ha hp]
  simp only [based, shear, total, Function.comp_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [deformation_split ha w v (P.center i)]
  simp only [P.pairing_add ν hp]

end Experiment

/-- Control the sum of higher-order contributions for all variations of
the required size. The quadratic velocity has the extra inversion sign. -/
structure HigherControl (P : ℝ → Experiment) (ν : CriticalState) : Prop where
  odd : ∀ C : ℝ, 0 ≤ C → ∀ U : ℝ → Site → Variation,
    (∀ a, 0 < a → ∀ o, InversionOdd o (U a o) ∧ OrderBound 1 C a o (U a o)) →
      Tendsto (fun a => (P a).based ν (U a)) (𝓝[>] 0) (𝓝 0)
  tail : ∀ C : ℝ, 0 ≤ C → ∀ U : ℝ → Site → Variation,
    (∀ a, 0 < a → ∀ o, OrderBound 2 C a o (U a o)) →
      Tendsto (fun a => (P a).based ν (U a)) (𝓝[>] 0) (𝓝 0)

/-- The local comparisons needed on the unmodified finite experiments.
The input does not mention a limiting stress or any continuum response. -/
structure AffineComparison (P : ℝ → Experiment) (ν : CriticalState)
    (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ) (Δ : ℝ)
    (f : Fin m → RealTest) : Prop extends HigherControl P ν where
  valid : ∀ᶠ a in 𝓝[>] (0 : ℝ), Valid (P a) z a f
  tensor : ∀ H : Point 2 → Tensor, IsTensorTest H → (∀ x, (H x).trace = 0) →
    Tendsto (fun a => smearedMoment ν z ℓ a H f - (P a).shear ν a H)
      (𝓝[>] 0) (𝓝 0)
  skew : ∀ v, IsCompactFamily v →
    Tendsto (fun a => (P a).shear ν a (rotation v)) (𝓝[>] 0) (𝓝 0)
  scale : ∀ v, IsCompactFamily v →
    Tendsto (fun a => (P a).based ν (dilation a Δ v)) (𝓝[>] 0) (𝓝 0)
  translate : ∀ v, IsCompactFamily v →
    Tendsto (fun a => (P a).based ν (rigid a v)) (𝓝[>] 0) (𝓝 0)

theorem AffineComparison.balance {P : ℝ → Experiment} (h : AffineComparison P ν z ℓ Δ f)
    (v : Fin 3 → RealTest) (hv : IsCompactFamily v) :
    Tendsto (fun a => smearedMoment ν z ℓ a (strain v) f - sourceMoment ν z Δ a v f)
      (𝓝[>] 0) (𝓝 0) := by
  have ht := h.tensor _ (project_test (strain_test hv)) (project_trace _)
  have ho := h.odd _ (size_nonneg v Δ 1) (fun a => quadratic a Δ v)
    (fun _ ha o => ⟨quadratic_odd _ _ _ _, quadratic_bound ha Δ v o⟩)
  have hr := h.tail _ (size_nonneg v Δ 2) (fun a => remainder a Δ v)
    (fun _ ha o => remainder_bound ha Δ v o)
  have hall := ((((ht.sub (h.skew v hv)).sub (h.scale v hv)).sub (h.translate v hv)).sub ho).sub hr
  simp only [sub_zero] at hall
  refine hall.congr' ?_
  filter_upwards [self_mem_nhdsWithin, h.valid] with a ha hp
  have he : smearedMoment ν z ℓ a (project (strain v)) f = smearedMoment ν z ℓ a (strain v) f := by
    simp only [smearedMoment, project, contract_traceless_part]
  rw [he, (P a).expansion ν ha hp]
  ring

theorem ward_of_affine (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hT : HasSmearedLimit ν z ℓ T)
    (hc : ∀ (m : ℕ) (f : Fin m → RealTest), IsCompactFamily f →
      ∃ P : ℝ → Experiment, AffineComparison P ν z ℓ Δ f) :
    HasWardIdentity μ Δ T := by
  apply (ward_iff_balance hl hT).mpr
  intro m f hf
  obtain ⟨_, h⟩ := hc m f hf
  exact h.balance

end StressTensor.Ward
end
