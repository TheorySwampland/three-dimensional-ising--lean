module

public import StressTensor.IsingIII.EvenCurrent.Partition.Sum
public import StressTensor.IsingIII.EvenCurrent.Exterior.Main
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Global translation balance of magnetic products at any configuration
of distinct points. The local cutoff radius and exterior vectors are
chosen before the current and its degree. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open Filter MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.IsingIII.RadialSpin
open StressTensor.IsingIII.RadialSpin.Odd (insertAt)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {χ : RealTest} {u : Space μ}

/-- A conserved field of degree greater than two has zero total flux
around the magnetic points. Each summand uses the same exterior reading
as the corresponding one-point variation of the product. -/
theorem magnetic_partition (hχ : Odd.Cutoff χ) (hu : Mode hcf.1 Δ u)
    {k : ℕ} {y : Config 2 k} (hy : Function.Injective y) :
    ∃ R : ℝ, ∃ hR : 0 < R, ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s ≤ R / 1024 ∧
      (∀ i j, i ≠ j → 4 * (s + s) < radius (y i - y j)) ∧
      ∃ H : Fin k → Ambient μ, (∀ i, H i ∈ localSpace μ (outsideAt (y i) R)) ∧
        (∀ i, ∀ x : Point 2, ⟪insertAt hμ hcf.1 Δ u x s, H i⟫ =
          ∫ ω, ∏ j, insertAt hμ hcf.1 Δ u ((Function.update y i x) j) s ω ∂μ.toMeasure) ∧
        ∀ d : ℝ, 2 < d → ∀ J : Odd.Field μ, Odd.Conserved hμ hcf.1 d J → ∀ j,
          (∑ i, Odd.moment hμ hcf.1 d J s (Odd.rescale χ (y i) R hχ.compact hR)
            (insertAt hμ hcf.1 Δ u (y i) s) (H i) (fun _ => 1) j) = 0 := by
  obtain ⟨R, hR, _, hg⟩ := Odd.partition_radius hy
  obtain ⟨C, hC⟩ := (Set.finite_range (fun i => radius (y i))).bddAbove
  let B := max 0 C + R
  have hB : 0 < B := add_pos_of_nonneg_of_pos (le_max_left _ _) hR
  have hyB (i : Fin k) : radius (y i) + R ≤ B :=
    add_le_add ((hC (Set.mem_range_self i)).trans (le_max_right _ _)) le_rfl
  let M := 16 * B + R
  have hM : 0 < M := by unfold M; positivity
  have hBM : 16 * B < M := lt_add_of_pos_right _ hR
  refine ⟨R, hR, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show 0 < R / 1024 by positivity)] with s hs'
  obtain ⟨hs, hsR⟩ := hs'
  have hsep (i j : Fin k) (hij : i ≠ j) : R + s ≤ radius (y i - y j) := by
    linarith only [hg i j hij, hsR, hR]
  obtain ⟨H, hH, hp, hflux⟩ := magnetic_decomposition hμ hcf hu hs hsep
  refine ⟨hs, hsR.le, ?_, H, hH, hp, ?_⟩
  · intro i j hij
    linarith only [hg i j hij, hsR, hR]
  intro d hd J hJ j
  have hF : Odd.Density.magneticProduct hμ hcf.1 u hu y s ∈ localSpace μ (inside B) := by
    refine Odd.Density.magneticProduct_local hμ hcf.1 hu hs fun i =>
      (insideAt_contained _ _).trans ?_
    intro z hz
    change radius z < s + radius (y i) at hz
    change radius z < B
    linarith only [hsR, hR, hyB i, hz]
  have hsM : 1024 * s < M := by unfold M; linarith only [hsR, hB]
  have he := exterior_zero hμ hcf hJ hd hχ hs hB
    (Odd.Density.magneticProduct_bounded hμ hcf.1 hu y s) hF hM hBM hsM j
  have ht := magnetic_flux_sum hμ hcf hχ hu hR hg hs hsR.le hyB hM hBM
    (exterior_one_local μ) hJ j
  exact (Finset.sum_congr rfl fun i _ => (hflux hJ i _ j).symm).trans (ht.trans he)

end StressTensor.IsingIII.EvenCurrent
end
