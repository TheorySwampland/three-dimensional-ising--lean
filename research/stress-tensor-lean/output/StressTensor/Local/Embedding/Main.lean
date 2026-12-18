module

public import StressTensor.Local.Embedding.Cut
public import StressTensor.Local.Bare

/-! Fixed relative detector width, fixed integer cutoff, arbitrary
magnetic degree or exterior cosine. Every choice of integer widths with
the same limiting ratio gives the same integrated limit. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Embedding

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ δ : ℝ} {M L m : ℕ} {ρ g : RealTest}
    {f : Fin m → RealTest} {R : ℕ → ℝ} {s : ℕ → ℕ} {t : ℝ → ℕ}
    (h : IsMagneticCFTLimit ν z μ W Δ) (hM : 0 < M) (hML : M < L)

include h hM hML

theorem magnetic_common (hδ : 0 < δ) (hi : ∀ y ∈ tsupport ⇑ρ, ‖y‖ < 1/8)
    (hf : IsCompactFamily f)
    (ho : ∀ y ∈ tsupport ⇑ρ, ∀ i, tsupport ⇑(f i) ⊆ {v | δ*M < ‖v-y‖ ∧ ‖v-y‖ < δ*L})
    (A : Tensor) :
    ∃ l : ℝ, ∀ (R : ℕ → ℝ) (s : ℕ → ℕ), Tendsto R atTop atTop →
      Tendsto s atTop atTop → Tendsto (fun n => (s n:ℝ) / R n) atTop (𝓝 δ) →
      Tendsto (fun n => Affine.X ν z ρ f A (R n) (s n) M) atTop (𝓝 l) := by
  have hp : ∀ y ∈ tsupport ⇑ρ, AtPoint (single ν M A (Unit.magnetic z f)) δ y := by
    intro y hy R s x hR hs hr hx
    exact single_limit (R := R) (x := x) (G := Unit.magnetic z f) hs
      ((hR.eventually (eventually_gt_atTop 0)).mono fun n hn => bare_magnetic_local z hn hf (x n))
      (magnetic_limit h hM hML hR hs hr hδ hx (ho y hy) A)
      (mean_limit h hM hML hR hs hr hδ hx A)
      (bare_magnetic h hR hf x)
  obtain ⟨l,hl⟩ := cut_limit hi hδ hp
  refine ⟨l,fun R s hR hs hr => (hl R s hR hs hr).congr' ?_⟩
  filter_upwards [hR.eventually (eventually_gt_atTop 0)] with n hn
  exact (Affine.X_eq ν (s n) A z ρ f hn M hi).symm

theorem magnetic_X (ht : Tendsto t atTop atTop)
    (hratio : Tendsto (fun R => (t R:ℝ) / R) atTop (𝓝 δ)) (hδ : 0 < δ)
    (hi : ∀ y ∈ tsupport ⇑ρ, ‖y‖ < 1/8) (hf : IsCompactFamily f)
    (ho : ∀ y ∈ tsupport ⇑ρ, ∀ i, tsupport ⇑(f i) ⊆ {v | δ*M < ‖v-y‖ ∧ ‖v-y‖ < δ*L})
    (A : Tensor) :
    ∃ l : ℝ, Tendsto (fun R => Affine.X ν z ρ f A R (t R) M) atTop (𝓝 l) := by
  obtain ⟨l,hl⟩ := magnetic_common h hM hML hδ hi hf ho A
  exact ⟨l,tendsto_iff_seq_tendsto.mpr fun R hR => hl R (t ∘ R) hR (ht.comp hR)
    (hratio.comp hR)⟩

theorem cosine_common (hδ : 0 < δ) (hi : ∀ y ∈ tsupport ⇑ρ, ‖y‖ < 1/8)
    (hf : HasCompactSupport ⇑g)
    (ho : ∀ y ∈ tsupport ⇑ρ, tsupport ⇑g ⊆ {v | δ*M < ‖v-y‖ ∧ ‖v-y‖ < δ*L})
    (A : Tensor) :
    ∃ l : ℝ, ∀ (R : ℕ → ℝ) (s : ℕ → ℕ), Tendsto R atTop atTop →
      Tendsto s atTop atTop → Tendsto (fun n => (s n:ℝ) / R n) atTop (𝓝 δ) →
      Tendsto (fun n => Affine.cut ν ρ A (fun σ => Real.cos
        ((z (R n)⁻¹ : ℝ) * rawMagnetization (R n)⁻¹ σ g)) (R n) (s n) M)
        atTop (𝓝 l) := by
  let G := fun (r : ℝ) (σ : SpinConfiguration) =>
    Real.cos ((z r⁻¹ : ℝ) * rawMagnetization r⁻¹ σ g)
  apply cut_limit (G := G) hi hδ
  intro y hy R s x hR hs hr hx
  exact single_limit (R := R) (x := x) (G := G) hs
    ((hR.eventually (eventually_gt_atTop 0)).mono fun n hn => bare_cosine_local z hn hf (x n))
    (cosine_limit h hM hML hR hs hr hδ hx (ho y hy) A)
    (mean_limit h hM hML hR hs hr hδ hx A)
    (bare_cosine h hR hf x)

theorem cosine_cut (hR : Tendsto R atTop atTop) (hs : Tendsto s atTop atTop)
    (hratio : Tendsto (fun n => (s n:ℝ) / R n) atTop (𝓝 δ)) (hδ : 0 < δ)
    (hi : ∀ y ∈ tsupport ⇑ρ, ‖y‖ < 1/8) (hf : HasCompactSupport ⇑g)
    (ho : ∀ y ∈ tsupport ⇑ρ, tsupport ⇑g ⊆ {v | δ*M < ‖v-y‖ ∧ ‖v-y‖ < δ*L})
    (A : Tensor) :
    ∃ l : ℝ, Tendsto (fun n => Affine.cut ν ρ A (fun σ => Real.cos
      ((z (R n)⁻¹ : ℝ) * rawMagnetization (R n)⁻¹ σ g)) (R n) (s n) M)
      atTop (𝓝 l) := by
  obtain ⟨l,hl⟩ := cosine_common h hM hML hδ hi hf ho A
  exact ⟨l,hl R s hR hs hratio⟩

end StressTensor.Local.Embedding
end
