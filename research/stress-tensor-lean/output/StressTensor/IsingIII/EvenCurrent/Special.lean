module

public import StressTensor.IsingIII.EvenCurrent.Density
public import StressTensor.IsingIII.EvenCurrent.Tensor.Main
public import StressTensor.IsingIII.EvenCurrent.Cutoff.Main
public import StressTensor.IsingIII.EvenCurrent.Bridge.Main
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Charge.Main
import Mathlib.Tactic.Ring

/-! A special conformal transformation turns a vanishing constant
charge into a constraint on the linear flux. The parameter varies
near zero while the annulus and the far exterior reading stay fixed. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open Filter MeasureTheory UniqueCFT UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RadialSpin
open StressTensor.IsingIII.RadialSpin.Odd
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ s : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {n : ℕ} {J : Rank.Index (n+2) → Space μ} {u : Space μ} {χ : RealTest}

local notation "energy" => (n:ℝ)+3

/-- In the transformed variables all fluxes vanish on the same open
parameter neighborhood. Only the magnetic state at the center and the
current itself need to be primary. -/
theorem transported_zero (hJ : ∀ w, Odd.Conserved hμ hcf.1 energy (Rank.slice J w))
    (hc : Rank.Covariant hμ J) (hp : ∀ v, UniqueCFT.Radial.Primary hμ hcf.1 energy (J v))
    (hu : UniqueCFT.Radial.Primary hμ hcf.1 Δ u) (hχ : Odd.Cutoff χ)
    (hs : 0 < s) (hb : s ≤ 1/1024)
    (h₀ : ∀ H ∈ localSpace μ (outside 1), ∀ v, Rank.constantFlux hμ hcf.1 energy J s χ u H v = 0)
    {G : Ambient μ} (hG : G ∈ localSpace μ (outside 2)) :
    ∀ᶠ b : Point 2 in 𝓝 0, ∀ v : Rank.Index (n+1),
      (∫ x, ∑ w, frameWeight b x v w *
        density χ (current hμ hcf.1 energy J s u G) w x) = 0 := by
  have hm (v) := (hp v).mode
  have hf := current_continuous hμ hcf.1 hm s u
  filter_upwards [pull_cutoff hχ, eventually_regular,
    current_transform hμ hcf hc hp hs hb hu hG] with b htest hreg hpair v
  obtain ⟨ψ, hψ, hdiff, hpole, hder⟩ := htest
  obtain ⟨H, hH, hread⟩ := hpair
  have hh := change_flux hχ hψ hreg hpole hder _ _ (hf G) (hf H)
    (by rw [show ((n+1 : ℕ) : ℝ) + 2 = energy by push_cast; ring]; exact hread) v
  rw [density_weight hχ (hf G) hreg, ← hh]
  have hz := (moment_of_cutoff hμ hcf (hJ (Fin.tail v)) hu.mode hχ hψ hdiff hs hb hH
    (v 0)).trans (h₀ H hH v)
  simpa only [Odd.moment, Rank.slice, Fin.cons_self_tail, one_mul, current] using hz

/-- Symmetry of the first moment gives the skew-linear identity. One
half-scale contraction then allows every exterior reading. -/
theorem skew_of_constant (hJ : ∀ w, Odd.Conserved hμ hcf.1 energy (Rank.slice J w))
    (hc : Rank.Covariant hμ J) (hp : ∀ v, UniqueCFT.Radial.Primary hμ hcf.1 energy (J v))
    (hu : UniqueCFT.Radial.Primary hμ hcf.1 Δ u) (hχ : Odd.Cutoff χ)
    (hs : 0 < s) (hb : s ≤ 1/1024)
    (h₀ : ∀ H ∈ localSpace μ (outside 1), ∀ v, Rank.constantFlux hμ hcf.1 energy J s χ u H v = 0)
    (G : Ambient μ) (hG : G ∈ localSpace μ (outside 1)) (v : Rank.Index (n+2)) :
    Rank.skew (Rank.linearFlux hμ hcf.1 energy J s χ u G) v = 0 := by
  rw [Rank.skew_linearFlux]
  apply rotation_of_far hμ hcf (hJ _) hu.mode hχ hs hb hG
  intro H hH
  have hf := current_continuous hμ hcf.1 (fun w => (hp w).mode) s u H
  have h := symmetry_of_weight hχ hf (transported_zero hμ hcf hJ hc hp hu hχ hs hb h₀ hH)
    (v 0) (Fin.cons (v 1) (Fin.tail (Fin.tail v))) 0
  rw [Fin.update_cons_zero, Fin.cons_zero] at h
  exact sub_eq_zero.mpr h

end StressTensor.IsingIII.EvenCurrent
end
