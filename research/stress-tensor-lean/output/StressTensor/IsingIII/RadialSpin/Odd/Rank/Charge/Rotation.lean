module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Charge.Main
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Charge.Trace
import Mathlib.Tactic.Ring

/-! Both the antisymmetric linear charge and its trace transform
covariantly. The trace is a symmetric traceless tensor, even before
using any spectral restriction on its energy. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {n : ℕ} {u : Space μ}

theorem rotation_states {J : Index (n+2) → Space μ}
    (hsym : Symmetric J) (ht : Tracefree J) (hc : Covariant hμ J)
    (hp : ∀ v, UniqueCFT.Radial.Primary hμ hcf.1 ((n:ℝ)+3) (J v))
    (hu : Mode hcf.1 Δ u) (hn : spin hμ u = -u) (hv : ∀ w, reflect hμ w u = u) :
    ∃ B : Index (n+2) → Space μ,
      (∀ {χ : RealTest}, Cutoff χ → ∀ {s : ℝ}, 0 < s → s ≤ 1/1024 → ∀ v,
        Records (B v) (fun G => skew (linearFlux hμ hcf.1 ((n:ℝ)+3) J s χ u G) v)) ∧
      Covariant hμ B ∧ (∀ v, Mode hcf.1 (Δ+n) (B v)) ∧
      ((∀ v, UniqueCFT.Radial.Even hμ (J v)) → ∀ v, spin hμ (B v) = -B v) ∧
      ((∀ v, spin hμ (J v) = -J v) → ∀ v, UniqueCFT.Radial.Even hμ (B v)) := by
  obtain ⟨B, hr, hm, he, ho⟩ :=
    rotation_family hμ hcf (slice_conserved hμ hcf hsym ht hc hp) hu hn
  refine ⟨B, hr, covariant_of_reading hμ ?_, ?_, he, ho⟩
  · obtain ⟨χ, hχ⟩ := exists_cutoff
    have hs : (0:ℝ) < 1/1024 := by norm_num
    let L := linearFlux hμ hcf.1 ((n:ℝ)+3) J (1/1024) χ u
    have hx (x : Space μ) : reading B x = skew (L x.val) :=
      reading_eq (f := fun G => skew (L G)) (hr hχ hs le_rfl) x
    intro i j hij t x v
    have hL : rotate i j t (L (turnLp hμ i j t x.val)) = L x.val :=
      funext (linearFlux_rotate hμ hcf.1 hc (fun w => (hp w).mode) hχ hv _ x.val hij t)
    rw [hx, hx, turnLp_val, rotate_skew, hL]
  rw [show Δ + (n:ℝ) = (n:ℝ)+3+Δ-3 by ring]
  exact hm

/-- Once a further current index is available the charge trace is
already determined by the rotation charge. -/
theorem trace_states {J B : Index (n+3) → Space μ}
    (hsym : Symmetric J) (ht : Tracefree J) (hc : Covariant hμ J)
    (hm : ∀ v, Mode hcf.1 d (J v)) (hv : ∀ w, reflect hμ w u = u)
    {χ : RealTest} (hχ : Cutoff χ) {s : ℝ}
    (hr : ∀ v, Records (B v) (fun G => skew (linearFlux hμ hcf.1 d J s χ u G) v)) :
    (∀ v, Records (contract B v) (fun G => traceHead (linearFlux hμ hcf.1 d J s χ u G) v)) ∧
      Symmetric (contract B) ∧ Tracefree (contract B) ∧ Covariant hμ (contract B) := by
  let L := linearFlux hμ hcf.1 d J s χ u
  have h₁ : ∀ G, lowerSymmetric (L G) := linearFlux_symmetric hμ hcf.1 hsym hm s hχ u
  have h₂ : ∀ G, lowerTracefree (L G) := linearFlux_tracefree hμ hcf.1 ht hm s hχ u
  have hD := contract_records (L := L) hr h₁ h₂
  have hx (x : Space μ) : reading (contract B) x = traceHead (L x.val) :=
    reading_eq (f := fun G => traceHead (L G)) hD x
  refine ⟨hD, symmetric_of_reading ?_, tracefree_of_reading ?_, covariant_of_reading hμ ?_⟩
  · intro x
    rw [hx]
    exact traceHead_symmetric (h₁ _)
  · intro x
    rw [hx]
    exact traceHead_tracefree (h₂ _)
  intro i j hij t x v
  have hL : rotate i j t (L (turnLp hμ i j t x.val)) = L x.val :=
    funext (linearFlux_rotate hμ hcf.1 hc hm hχ hv _ x.val hij t)
  rw [hx, hx, turnLp_val, rotate_traceHead, hL]

end StressTensor.IsingIII.RadialSpin.Odd.Rank
end
