module

public import StressTensor.Affine.Amplified.Projected
public import StressTensor.Affine.Amplified.Mask
public import StressTensor.Affine.Replica.Main

/-! Uniform inputs for a noisy report and the report with a subset of
its sites erased. Only cells meeting a jump need to be charged, and
each of the two observations may use its own set of such cells. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Amplified

open Filter QFTModel.Ising3D UniqueCFT.Overlap UniqueCFT.Observation.Mixture
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open StressTensor.Affine.Translation (Input)

theorem exists_input (ν : CriticalState) {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ ε θ K J : ℝ, 0 < ε ∧ 0 < θ ∧ 0 < K ∧ 0 < J ∧ ∀ᶠ s : ℝ in atTop,
      ∀ M : ℝ, 1 ≤ M → M ≤ s^ε →
      ∀ (D : Finset Site) (b : Site → ℝ) {κ : Type} [DecidableEq κ]
        (π : ↥D → κ) (bad : Finset ↥D),
        (D.card : ℝ) ≤ M^3 * s^3 →
        (∀ i ∈ D, (b i)^2 ≤ d / varianceScale ν s) →
        (∀ i j, π i = π j → (latticeRadius (i.val - j.val) : ℝ) ≤ 2 * s^(-δ) * s) →
        (bad.card : ℝ) ≤ s^(-δ) * M^3 * s^3 →
        (∀ i j, π i = π j → i ∉ bad → b i.val = b j.val) →
        Input (prior ν D) (exterior (lowSplit π) (signal D b))
          (interiorSignal (lowSplit π) (signal D b)) (s^(20*θ)) (Real.exp (K * M^6)) J := by
  obtain ⟨K, hK, hk⟩ := input_of_moment ν hd
  obtain ⟨ε, θ, J, hε, hθ, hJ, hj⟩ := Replica.high_exp ν hd hδ hδ'
  refine ⟨ε, θ, K, J, hε, hθ, hK, hJ, ?_⟩
  filter_upwards [hj, eventually_ge_atTop (1 : ℝ)] with s hs hs'
  intro M hm hM D b κ _ π bad hv hb hπ hc hg
  exact hk s M hs' hm D b hv hb π (hs M hm hM D b π bad hv hb hπ hc hg)

theorem exists_input_pair (ν : CriticalState) {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ)
    (hδ' : δ < 1) :
    ∃ ε θ K J : ℝ, 0 < ε ∧ 0 < θ ∧ 0 < K ∧ 0 < J ∧ ∀ᶠ s : ℝ in atTop,
      ∀ M : ℝ, 1 ≤ M → M ≤ s^ε →
      ∀ (D : Finset Site) (b : Site → ℝ) {κ : Type} [DecidableEq κ]
        (π : ↥D → κ) (S bad bad' : Finset ↥D),
        (D.card : ℝ) ≤ M^3 * s^3 →
        (∀ i ∈ D, (b i)^2 ≤ d / varianceScale ν s) →
        (∀ i j, π i = π j → (latticeRadius (i.val - j.val) : ℝ) ≤ 2 * s^(-δ) * s) →
        (bad.card : ℝ) ≤ s^(-δ) * M^3 * s^3 →
        (∀ i j, π i = π j → i ∉ bad → b i.val = b j.val) →
        (bad'.card : ℝ) ≤ s^(-δ) * M^3 * s^3 →
        (∀ i j, π i = π j → i ∉ bad' → mask S b i.val = mask S b j.val) →
        let L := lowSplit π
        let X := signal D b
        let Y := fun ω => select S (X ω) 0
        Input (prior ν D) (exterior L X) (interiorSignal L X) (s^(20*θ)) (Real.exp (K * M^6)) J ∧
        Input (prior ν D) (exterior L Y) (interiorSignal L Y) (s^(20*θ)) (Real.exp (K * M^6)) J := by
  obtain ⟨ε, θ, K, J, hε, hθ, hK, hJ, h⟩ := exists_input ν hd hδ hδ'
  refine ⟨ε, θ, K, J, hε, hθ, hK, hJ, ?_⟩
  filter_upwards [h] with s hs
  intro M hm hM D b κ _ π S bad bad' hv hb hπ hc hg hc' hg'
  refine ⟨hs M hm hM D b π bad hv hb hπ hc hg, ?_⟩
  simpa only [select_signal] using hs M hm hM D (mask S b) π bad' hv
    (mask_bound S b hb) hπ hc' hg'

end StressTensor.Affine.Amplified
end
