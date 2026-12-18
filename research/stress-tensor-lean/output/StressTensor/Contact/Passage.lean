module

public import StressTensor.Contact.Center
public import StressTensor.Contact.Main
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The lattice shear and the unnoised affine sum differ by a quantity
tending to zero. This comparison takes place before selecting any
continuum kernel for the stress insertion. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Unit (Cell Channel Approximation)
open StressTensor.Mirror (Character Frame)
open StressTensor.Agreement (cutStep NearRemoval)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {θ l ω δ τ d : ℝ} {P : Tensor → Cell}
    {m : ℕ} {H : Point 2 → Tensor} {f : Fin m → RealTest}
    {μ : FieldLaw} {W : WightmanFamily 2} {Δ : ℝ} {o : Origin ν}

structure AffineAgreement (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (ℓ : ℝ × ℝ) (P : Tensor → Cell) : Prop where
  lattice : NearRemoval ν z ℓ
  cell : AffineRemoval ν z P
  outer : ∀ (m : ℕ) (f : Fin m → RealTest), IsCompactFamily f →
    ∀ H : Point 2 → Tensor, IsTensorTest H → (∀ x, (H x).trace = 0) →
    ∀ ρ : ℝ, 0 < ρ →
      Tendsto (fun a => (∫ p, cutStep ν z ℓ H f ρ a p) - affineCut ν z P H f ρ a)
        (𝓝[>] 0) (𝓝 0)

theorem affine_agreement (h : IsMagneticCFTLimit ν z μ W Δ) (hb : PredictionBound ν ℓ)
    (hd : 0 < d) (ha : Approximation ν P ℓ d)
    (hr : Unit.Regime l ω δ τ) (hp : ∀ j : Channel, (P j.polarization).Size ν l ω)
    (hv : Cell.Covariant P) (k : Channel → Frame)
    (hk : ∀ j S, Character (k j) ((P j.polarization).value S))
    (hc : ∀ j : Channel, Controlled ν (P j.polarization) θ) (hθ : θ < o.exponent) :
    AffineAgreement ν z ℓ P :=
  ⟨removal h hb,affine_removal h hb hr hp hv k hk hc hθ,
    fun _ _ hf _ hH ht _ hρ => affine_comparison h hb hd ha hr hp hv hH ht hf hρ⟩

/-- The test windows can all overlap; only the trace convention is used.
The outer radius is fixed before taking the fine-mesh limit. -/
theorem AffineAgreement.tensor (h : AffineAgreement ν z ℓ P)
    (hf : IsCompactFamily f) (hH : IsTensorTest H) (ht : ∀ x, (H x).trace = 0) :
    Tendsto (fun a => smearedMoment ν z ℓ a H f - affineCut ν z P H f 0 a)
      (𝓝[>] 0) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε/4 := by positivity
  have hl := h.lattice m f hf H hH _ he
  have hc := h.cell m f hf H hH ht _ he
  obtain ⟨ρ,⟨h₁,h₂⟩,hρ⟩ := ((hl.and hc).and
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin)).exists
  have ho := h.outer m f hf H hH ht ρ hρ
  filter_upwards [h₁,h₂,Metric.tendsto_nhds.mp ho _ he] with a h₁' h₂' h₃
  rw [Real.dist_eq,sub_zero] at h₃ ⊢
  have h₄ := abs_sub_le (smearedMoment ν z ℓ a H f) (∫ p, cutStep ν z ℓ H f ρ a p)
    (affineCut ν z P H f ρ a)
  have h₅ := abs_sub_le (smearedMoment ν z ℓ a H f) (affineCut ν z P H f ρ a)
    (affineCut ν z P H f 0 a)
  rw [abs_sub_comm (affineCut ν z P H f 0 a)] at h₂'
  linarith only [h₁',h₂',h₃,h₄,h₅,hε]

theorem AffineAgreement.tensor_of_noise (h : AffineAgreement ν z ℓ P)
    (hf : IsCompactFamily f) (hH : IsTensorTest H) (ht : ∀ x, (H x).trace = 0)
    {Y : ℝ → ℝ} (hy : Tendsto (fun a => affineCut ν z P H f 0 a - Y a)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun a => smearedMoment ν z ℓ a H f - Y a) (𝓝[>] 0) (𝓝 0) := by
  simpa only [sub_add_sub_cancel,add_zero] using (h.tensor hf hH ht).add hy

end StressTensor.Contact
end
