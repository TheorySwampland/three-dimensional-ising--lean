module

public import StressTensor.IsingIII.RadialSpin.Odd.Visibility
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Charge.Main

/-! A parity-independent criterion for a tensor current to vanish.
Only the constant and skew-linear fluxes on one magnetic point are
tested. The trace and symmetry of the stress slot come from the model. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

open UniqueCFT.Radial
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η μ : FieldLaw}
    {R : WightmanFamily 2} {Δ d : ℝ} {a : ℕ → ℝ} {n : ℕ} {χ : RealTest}

theorem neutral_of_flux {p : NormalizationTest} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) {J : Index (n+2) → Space μ} {u : Space μ}
    (hc : ∀ {s : ℝ}, 0 < s → s ≤ 1/1024 → ∀ G ∈ localSpace μ (outside 1), ∀ v,
      constantFlux hμ hs d J s χ u G v = 0)
    (hr : ∀ {s : ℝ}, 0 < s → s ≤ 1/1024 → ∀ G ∈ localSpace μ (outside 1), ∀ v,
      skew (linearFlux hμ hs d J s χ u G) v = 0)
    (w : Index n) : Neutral hμ hs d (slice J w) u χ := by
  intro s hs' hb G hG
  constructor
  · intro j
    simpa only [constantFlux, Fin.tail_cons, Fin.cons_zero] using
      hc hs' hb G hG (Fin.cons j w)
  intro i j
  have he := hr hs' hb G hG (Fin.cons i (Fin.cons j w))
  simpa only [skew_linearFlux, Fin.tail_cons, Fin.cons_zero, Fin.cons_one] using he

variable (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    {J : Index (n+2) → Space (Probe.law η p)}

local notation "limitLaw" => IsFullScalingLimit.isSubsequentialScalingLimit (Probe.full h p) ha
local notation "scaleLaw" => Probe.scale h p

/-- A single cutoff for the two families of moments suffices. -/
theorem zero_of_flux (hsym : Symmetric J) (ht : Tracefree J) (hc : Covariant limitLaw J)
    (hp : ∀ v, UniqueCFT.Radial.Primary limitLaw scaleLaw ((n:ℝ)+3) (J v))
    (hχ : Cutoff χ)
    (h₀ : ∀ {s : ℝ}, 0 < s → s ≤ 1/1024 →
      ∀ G ∈ localSpace (Probe.law η p) (outside 1), ∀ v,
        constantFlux limitLaw scaleLaw ((n:ℝ)+3) J s χ (magnet h p) G v = 0)
    (h₁ : ∀ {s : ℝ}, 0 < s → s ≤ 1/1024 →
      ∀ G ∈ localSpace (Probe.law η p) (outside 1), ∀ v,
        skew (linearFlux limitLaw scaleLaw ((n:ℝ)+3) J s χ (magnet h p) G) v = 0) :
    J = 0 := by
  have hJ := slice_conserved limitLaw (Probe.conformal h p) hsym ht hc hp
  have hd : (0:ℝ) < (n:ℝ)+3 := by positivity
  funext v
  obtain ⟨⟨i, v⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+2) => Fin 3)).surjective v
  obtain ⟨⟨j, w⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Fin 3)).surjective v
  exact zero_of_neutral h p ha hd (hJ w) hχ (neutral_of_flux limitLaw scaleLaw h₀ h₁ w)
    i j (hp (Fin.cons i (Fin.cons j w)))

end StressTensor.IsingIII.RadialSpin.Odd.Rank
end
