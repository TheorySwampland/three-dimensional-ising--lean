module

public import StressTensor.Contact.CoarseCenter
import Mathlib.Tactic.Linarith

/-! Two-scale comparison in the order used for the macroscopic Ward
variation. Both the full spin product and the product excising the cell
have the same limiting reading on trace-free shear tests. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Unit (Channel)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ} {o : Origin ν}
    {μ : FieldLaw} {W : WightmanFamily 2} {Δ : ℝ} {l ω δ τ θ : ℝ} {N m : ℕ}
    {H : Point 2 → Tensor} {f : Fin m → RealTest}

def CoarseAgreement (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (ℓ : ℝ × ℝ) (ω : ℝ) : Prop :=
  ∀ (m : ℕ) (f : Fin m → RealTest), IsCompactFamily f →
    ∀ H : Point 2 → Tensor, IsTensorTest H → (∀ x, (H x).trace = 0) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ a in 𝓝[>] (0:ℝ),
      ∀ ρ : ℝ, (ρ = 0 ∨ ρ = 4 * coarseCutoff ω h * h) →
        |smearedMoment ν z ℓ a H f - affineCut ν z (coarse ν ω h) H f ρ a| ≤ ε

theorem CoarseMargin.of_regime (hr : Unit.Regime l ω δ τ) (ht : Margin o ω δ θ)
    (hN : 3 < N) : CoarseMargin o ω δ τ θ N :=
  ⟨ht,hr.cutoff_pos,hr.cutoff_lt_one,hr.gap,hr.margin,hr.power,hN⟩

theorem coarse_agreement (h : IsMagneticCFTLimit ν z μ W Δ) (hb : PredictionBound ν ℓ)
    (g : CoarseMargin o ω δ τ θ N) (hm : ∀ j : Channel, Affine.MassBound ν j.polarization)
    (hx : ∀ j : Channel, CoarseEstimate ν ℓ ω δ τ N j) :
    CoarseAgreement ν z ℓ ω := by
  intro m f hf H hH ht ε hε
  obtain ⟨R,M,hw⟩ := test_bound hH hf
  have hR := hw.radius
  have hc := centerFactor_pos hw.radius hw.constant
  have he := div_pos hε hc
  have hs (j : Channel) := coarse_slot h hb g (hm j) (hx j) m
    (show 1 ≤ 2*R+1 by linarith only [hR]) hw.constant he
  filter_upwards [hs .bond,hs .face] with y h₁ h₂
  filter_upwards [h₁,h₂,self_mem_nhdsWithin,mesh_zero.eventually_le_const zero_lt_one]
    with a ha hb' ha' hu ρ hρ
  have hcut : ⌈ρ/a⌉₊ = 0 ∨ ⌈ρ/a⌉₊ = ⌈4*coarseCutoff ω y*y/a⌉₊ := by
    rcases hρ with rfl|rfl
    · exact Or.inl (by simp)
    exact Or.inr rfl
  refine (coarse_center hw hf hH ht ha' hu he ρ ?_).trans_eq (div_mul_cancel₀ _ hc.ne')
  intro j
  cases j
  · exact ha _ hcut
  exact hb' _ hcut

namespace CoarseAgreement

variable (h : CoarseAgreement ν z ℓ ω) (hf : IsCompactFamily f)
    (hH : IsTensorTest H) (ht : ∀ x, (H x).trace = 0)
include h hf hH ht

theorem tensor (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ᶠ a in 𝓝[>] (0:ℝ),
      |smearedMoment ν z ℓ a H f - affineCut ν z (coarse ν ω y) H f 0 a| ≤ ε := by
  filter_upwards [h m f hf H hH ht ε hε] with y hy
  filter_upwards [hy] with a ha
  exact ha 0 (Or.inl rfl)

theorem cut (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ᶠ a in 𝓝[>] (0:ℝ),
      |smearedMoment ν z ℓ a H f -
        affineCut ν z (coarse ν ω y) H f (4 * coarseCutoff ω y * y) a| ≤ ε := by
  filter_upwards [h m f hf H hH ht ε hε] with y hy
  filter_upwards [hy] with a ha
  exact ha _ (Or.inr rfl)

theorem tensor_of_noise {Y : ℝ → ℝ → ℝ}
    (hy : ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ᶠ a in 𝓝[>] (0:ℝ),
      |affineCut ν z (coarse ν ω y) H f 0 a - Y y a| ≤ ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ᶠ a in 𝓝[>] (0:ℝ),
      |smearedMoment ν z ℓ a H f - Y y a| ≤ ε := by
  filter_upwards [h.tensor hf hH ht _ (half_pos hε),hy _ (half_pos hε)] with y h₁ h₂
  filter_upwards [h₁,h₂] with a h₁' h₂'
  exact (abs_sub_le _ (affineCut ν z (coarse ν ω y) H f 0 a) _).trans
    ((add_le_add h₁' h₂').trans_eq (add_halves ε))

end CoarseAgreement
end StressTensor.Contact
end
