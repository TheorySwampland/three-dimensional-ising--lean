module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Charge.Family
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Charge.Detection
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Conservation.Slice
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Shape.Main
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Transport.Main
import Mathlib.Tactic.Ring

/-! The constant magnetic charge of an arbitrary spin current transforms
as a symmetric traceless tensor of rank one lower. A single family of
vectors records all cutoffs, radii and exterior observations. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {n : ℕ} {J : Index (n+2) → Space μ} {u : Space μ}

/-- The magnetic leg reverses the spin character. No spatial reflection
law or separate conservation hypothesis for the current is needed. -/
theorem constant_states (hsym : Symmetric J) (ht : Tracefree J) (hc : Covariant hμ J)
    (hp : ∀ v, UniqueCFT.Radial.Primary hμ hcf.1 ((n:ℝ)+3) (J v))
    (hu : Mode hcf.1 Δ u) (hn : spin hμ u = -u) (hv : ∀ w, reflect hμ w u = u) :
    ∃ Q : Index (n+1) → Space μ,
      (∀ {χ : RealTest}, Cutoff χ → ∀ {s : ℝ}, 0 < s → s ≤ 1/1024 → ∀ v,
        Records (Q v) (fun G => constantFlux hμ hcf.1 ((n:ℝ)+3) J s χ u G v)) ∧
      Symmetric Q ∧ Tracefree Q ∧ Covariant hμ Q ∧
      (∀ v, Mode hcf.1 (Δ+((n:ℝ)+1)) (Q v)) ∧
      ((∀ v, UniqueCFT.Radial.Even hμ (J v)) → ∀ v, spin hμ (Q v) = -Q v) ∧
      ((∀ v, spin hμ (J v) = -J v) → ∀ v, UniqueCFT.Radial.Even hμ (Q v)) := by
  have hJ := slice_conserved hμ hcf hsym ht hc hp
  obtain ⟨Q, hr, hm, he, ho⟩ := constant_family hμ hcf hJ hu hn
  obtain ⟨χ, hχ⟩ := exists_cutoff
  have hs : (0:ℝ) < 1/1024 := by norm_num
  have hr' (x : Space μ) : reading Q x =
      constantFlux hμ hcf.1 ((n:ℝ)+3) J (1/1024) χ u x.val :=
    reading_eq (hr hχ hs le_rfl) x
  have hj (v) := (hp v).mode
  refine ⟨Q, hr, symmetric_of_reading ?_, tracefree_of_reading ?_,
    covariant_of_reading hμ ?_, ?_, he, ho⟩
  · intro x
    rw [hr']
    exact constantFlux_symmetric hμ hcf.1 hsym hj _ hχ u x.val
  · intro x
    rw [hr']
    exact constantFlux_tracefree hμ hcf.1 ht hj _ hχ u x.val
  · intro i j hij t x v
    rw [hr', hr', turnLp_val]
    exact constantFlux_rotate hμ hcf.1 hc hj hχ hv _ x.val hij t v
  rw [show Δ + ((n:ℝ)+1) = (n:ℝ)+3+Δ-2 by ring]
  exact hm

end StressTensor.IsingIII.RadialSpin.Odd.Rank
end
