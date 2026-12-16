module

public import UniqueCFT.Model.Report.Null.FarExpansion
public import UniqueCFT.Lattice.Report.Arc.Far.SampleLevels

/-! The lattice sum of the exterior part of a single test agrees
with the sum of the retained levels. No volume normalization occurs
in this comparison. The cutoff is fixed before choosing the test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open _root_.UniqueCFT.Radial (level)
open Rigidity.Profile (Cutoff site)
open Arc (Mark Local MeanContinuous Position)
open Arc.Far
open scoped Classical TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw} {Δ : ℝ}
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    {A Y : Type} [CommRing A] [Algebra ℝ A] [Fintype Y]
    {τ : Type*} (J : ℕ → Rigidity.Profile.Grid (τ × Fin 3) → Local A Y)
    (ℓ : Local A Y →ₗ[A] A) (l : A →ₗ[ℝ] ℝ)

def far_sample (V : Local A Y) (n : ℕ) (y : Rigidity.Profile.Grid (τ × Fin 3)) (z : Site) :=
  l (ℓ (Arc.prod A Y (J n y) (shiftA A Y z V)))

variable [FiniteDimensional ℝ A] {B : Base A}
    {w : Radial.Weight} {a : Y} {q : A ⊗[ℝ] Radial.Space Y}
    {J ℓ l} [Fintype τ] [DecidableEq τ] [Nontrivial τ]
    (L : ∀ e, Local A Y →ₗ[A] Mark A ↥(level hcf.1 e))
    (M : ∀ e, Mark A ↥(level hcf.1 e) →ₗ[A] Local A Y)
    {U b d : ℕ} {χ ζ : Position → ℝ} {r s : ℝ}

theorem far_sum
    (hlm : ∀ e v, L e (M e v) = v)
    (ho : ∀ e f, e ≠ f → (L e).comp (M f) = 0)
    (hfo : ∀ m p : ℕ, ∃ D : ℕ, ∀ V : Local A Y, (∀ e ∈ Set.Icc (0:ℝ) D, L e V = 0) →
      FiniteOrder m p (fun k => Resampling.project B w a q k V))
    (hJ : Framed ((Sample.scale τ 1 (U+1)).pull (Entry.point (b := b)))
      (fun i => i.point.u) (fun i => i.point.width) (fun i => J i.n i.y))
    (hℓ : MeanContinuous ℓ) (hz : ∀ X ∈ Resampling.extended B w a q, ℓ X = 0)
    (hq : Resampling.RegularEnergy w a q) (l : A →ₗ[ℝ] ℝ) (e₀ : ℝ)
    (hχ : Cutoff χ r) (hζ : Cutoff ζ s) (hb : 2 ≤ b) (hd : 0 < d) (N : ℕ) :
    ∃ D : ℕ, ∀ V : Local A Y, (∀ e < e₀, L e V = 0) →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ n (y : Rigidity.Profile.Grid (τ × Fin 3)) (ε S : ℝ),
        let x := site b n y
        let H := (b:ℝ)^n
        0 < ε → ε ≤ S → H ≤ (H*ε)^d → s*S ≤ H^U →
        ‖x‖ + r*ε ≤ S → (r+1)*ε ≤ (Rigidity.Profile.separation τ).val x →
        |Entry.lattice b χ ζ (far_sample J ℓ l) V n y ε S -
          ∑ e ∈ retainedLevels hμ hcf e₀ D,
            Entry.lattice b χ ζ (far_sample J ℓ l) (M e (L e V)) n y ε S| ≤ K / H^N := by
  apply Entry.sum_expansion (far_sample J ℓ l) (fun e V => M e (L e V))
    (fun V => ∀ e < e₀, L e V = 0) (retainedLevels hμ hcf e₀)
    hχ hζ hb hd U N
  exact far_expansion hμ hcf Entry.point L M hlm ho hfo hJ hℓ hz hq l e₀

end UniqueCFT.Report.Null
end
