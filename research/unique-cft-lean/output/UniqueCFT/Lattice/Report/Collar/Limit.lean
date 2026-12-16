module

public import UniqueCFT.Lattice.Report.Collar.Annular
import IsingI.Auxiliary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The full microscopic transfer density on two copies of an arbitrary
subsequential scaling limit. The single coupling works simultaneously
for all pairs of positive separated macroscopic radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

open MeasureTheory Sharp UniqueCFT.Transfer

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {K : CorrelationKernel} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Copies P ν}
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open Entropy.Transfer (pair DensityLimit)
open Mixing (CrossRatioBound)

variable [IsProbabilityMeasure P] {U V J r b : ℕ → ℕ} {W : ℕ → Finset Site}
    {x y z x' y' C ε : ℝ}

/-- The integer radii and exterior host may depend on the sequence.
The coupling and subsequence are fixed first. -/
def AllRadii (a : ℕ → ℝ) (Z : Copies P ν) : Prop :=
  ∀ {U V J : ℕ → ℕ} {W : ℕ → Finset Site} {x y z : ℝ},
    0 < x → x < y → y < z →
    Physical a U x → Physical a V y → Physical a J z →
    (∀ᶠ n in atTop, box (J n) ⊆ W n) →
    ∃ (C : ℝ) (K : Lp ℝ 2 P), 1 ≤ C ∧
      DensityLimit (Z.draw ν (fun n => box (U n)) (fun n => W n \ box (V n))) C K

theorem Windows.allRadii (h : Windows p a Z) (hμ : IsSubsequentialScalingLimit ν p a μ) :
    AllRadii a Z := by
  obtain ⟨K, hK⟩ := EuclideanField.subsequential_limit_has_correlation_kernel ν p a μ hμ
  intro U V J W x y z hx hy hz hu hv hj hw
  obtain ⟨C, hc, hp⟩ := exists_prepared ν hμ.1 hx hy hz hu hv hj hw
  have hc' : 0 < C := zero_lt_one.trans_le hc
  have hcr : ∀ᶠ n in atTop, CrossRatioBound (pair ν.val (box (U n)) (W n \ box (V n))) C := by
    obtain ⟨r, b, _, _, _, _, _, _, _, h'⟩ := hp 1 zero_lt_one
    filter_upwards [h'] with n hn
    obtain ⟨_, hw', _⟩ := hn.2.2
    exact hw'.original
  have hh (δ : ℝ) (hδ : 0 < δ) : Estimated
      (remoteVector Z (fun n => box (U n)) (fun n => W n \ box (V n))) δ := by
    let ε := δ / (C + 4*C^2)
    have he : 0 < ε := by unfold ε; positivity
    obtain ⟨r, b, x', y', hx', hx'', hy', hr, hb, h'⟩ := hp ε he
    have heq : C * ε + 2*C*(C*ε+C*ε) = δ := by
      rw [show C * ε + 2*C*(C*ε+C*ε) = (C+4*C^2)*ε by ring]
      exact mul_div_cancel₀ _ (by positivity : C+4*C^2 ≠ 0)
    exact heq ▸ h.estimated hμ hK hx' hx'' (hx.trans hy) hy' hu hv hr hb hc'.le he h'
  obtain ⟨L,hL⟩ := limit_of_estimated hc'.le hcr hh
  exact ⟨C, L, hc, hL⟩

/-- No extra selector, spectral statement or Markov property of the
continuum field enters the conclusion. The finite lattice separator
and critical cross-ratio estimates provide the two-sided density bounds. -/
theorem exists_transfer_coupling (hμ : IsSubsequentialScalingLimit ν p a μ)
    {ι : Type*} [Countable ι] (f : ι → RealTest) :
    ∃ (u : ℕ → ℕ) (Z : Copies (Coupling.pairLaw μ) ν), StrictMono u ∧
      (∀ᵐ ω ∂Coupling.pairLaw μ, ∀ i,
        Tendsto (fun n => normalizedMagnetization ν p (a (u n)) (Z.sample n ω).1 (f i))
          atTop (𝓝 (ω.1.1 (f i))) ∧
        Tendsto (fun n => normalizedMagnetization ν p (a (u n)) (Z.sample n ω).2 (f i))
          atTop (𝓝 (ω.2.1 (f i)))) ∧
      Windows p (a ∘ u) Z ∧ AllRadii (a ∘ u) Z := by
  obtain ⟨u, spin, hu, hs, hf, hw⟩ := Coupling.exists_tile_sample hμ f
  have hμ' : IsSubsequentialScalingLimit ν p (a ∘ u) μ :=
    ⟨⟨fun n => hμ.1.1 _, hμ.1.2.comp hu.tendsto_atTop⟩, hμ.2.comp hu.tendsto_atTop⟩
  have h := windows_of_sample hs (hw Set.univ)
  have hx : MeasurePreserving Prod.fst (Coupling.pairLaw μ) (Coupling.law μ) :=
    measurePreserving_fst
  have hy : MeasurePreserving Prod.snd (Coupling.pairLaw μ) (Coupling.law μ) :=
    measurePreserving_snd
  refine ⟨u, Coupling.independentCopies hs, hu, ?_, h, h.allRadii hμ'⟩
  filter_upwards [hx.quasiMeasurePreserving.ae hf, hy.quasiMeasurePreserving.ae hf] with ω h₁ h₂
  exact fun i => ⟨h₁ i, h₂ i⟩

end UniqueCFT.Report.Collar
end
