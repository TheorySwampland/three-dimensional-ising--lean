module

public import UniqueCFT.Lattice.BubbleSliding
public import UniqueCFT.Field.RadialBasic
import UniqueCFT.Analysis.DyadicCompact
import UniqueCFT.Lattice.TwoPoint.Pointwise
import IsingI.Auxiliary
import IsingI.Moments

/-! Transfer of strict two-scale decay from all tangents to the original
lattice. The denominator in the two observations is exactly the same
lattice variance, so no comparison of probes or amplitude asymptotic enters. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.TwoPoint

open Filter
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (axialCorrelation)

variable {ν : CriticalState} {p : NormalizationTest}

/-- The unit and double axial separations of every weak tangent at a
single fixed probe satisfy the strict decay inequality. -/
def RadialDrop (ν : CriticalState) (p : NormalizationTest) : Prop :=
  ∀ {a : ℕ → ℝ} {μ : FieldLaw} {K : CorrelationKernel},
    IsSubsequentialScalingLimit ν p a μ → RepresentsSeparatedMoments μ K →
      2 * radial K 2 < radial K 1

/-- A strict inequality for each individual tangent forces a uniform
strict inequality at all sufficiently large real lattice radii. -/
theorem RadialDrop.axial_contraction (h : RadialDrop ν p) :
    ∃ θ : ℝ, θ < 1 ∧
      ∀ᶠ x : ℝ in atTop, 2 * axialCorrelation ν ⌊2 * x⌋₊ ≤ θ * axialCorrelation ν ⌊x⌋₊ := by
  apply Dyadic.contraction_of_subsequences (u := fun x => axialCorrelation ν ⌊x⌋₊)
    (v := fun x => 2 * axialCorrelation ν ⌊2 * x⌋₊)
  intro x hx hxlim
  let a := fun j => (x j)⁻¹
  have ha : IsVanishingMesh a :=
    ⟨fun j => inv_pos.mpr (hx j), tendsto_inv_atTop_zero.comp hxlim⟩
  obtain ⟨k, μ, hk, ht⟩ := IsingI.exists_weakly_convergent_subsequence ν p a ha
  obtain ⟨K, hK⟩ := EuclideanField.subsequential_limit_has_correlation_kernel ν p _ μ ht
  refine ⟨k, fun j => normalization ν p (a (k j)) ^ 2, radial K 1, 2 * radial K 2,
    hk.tendsto_atTop, fun _ => sq_nonneg _, ?_, ?_, h ht hK⟩
  · simpa only [radial, Function.comp_def, a, div_inv_eq_mul, one_mul] using
      tendsto_axial_two_point ht hK one_pos (tendsto_const_nhds (x := (1 : ℝ)))
  · have h₂ := tendsto_axial_two_point ht hK (by norm_num : (0 : ℝ) < 2)
      (tendsto_const_nhds (x := (2 : ℝ)))
    simpa only [radial, Function.comp_def, a, div_inv_eq_mul, mul_div_assoc] using
      h₂.const_mul 2

/-- Two strict powers follow without identifying the different tangents. -/
theorem RadialDrop.axial_sliding (h : RadialDrop ν p) : AxialSlidingPower ν := by
  obtain ⟨_, hθ, hc⟩ := h.axial_contraction
  exact axial_sliding_of_contraction ν hθ hc

/-- Strict sliding powers of the magnetic amplitude, in the Ising II units. -/
theorem RadialDrop.root_sliding (h : RadialDrop ν p) : RootSlidingPower ν :=
  h.axial_sliding.root

/-- Strict decrease of distance times covariance gives the two-scale drop. -/
theorem radial_drop_of_strict_anti
    (h : ∀ {a : ℕ → ℝ} {μ : FieldLaw} {K : CorrelationKernel},
      IsSubsequentialScalingLimit ν p a μ → RepresentsSeparatedMoments μ K →
        StrictAntiOn (fun s => s * radial K s) (Set.Ioi 0)) :
    RadialDrop ν p := by
  intro a μ K ht hK
  simpa only [one_mul] using h ht hK (show (1 : ℝ) ∈ Set.Ioi 0 from one_pos)
    (show (2 : ℝ) ∈ Set.Ioi 0 from by norm_num) (by norm_num)

end UniqueCFT.TwoPoint
end
