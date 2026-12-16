module

public import UniqueCFT.Lattice.Sharp.FiniteRows
public import UniqueCFT.Lattice.Transfer.Readout
public import UniqueCFT.Lattice.Observation.SignalGridBound

/-!
# A fixed physical cell size for arbitrary bounded tests

Select the resolution after the dose and the target error are fixed.
The finite-dimensional prediction then works uniformly in the lattice
and in the observed site family. The remaining term is the actual
posterior log cross ratio of the intervening band.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sharp

open MeasureTheory ProbabilityTheory Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Mixing UniqueCFT.Observation UniqueCFT.Overlap

universe u v w

private theorem choose_error {K ε : ℝ} (hK : 0 < K) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ z ≤ η,
      3 * Real.sqrt (2 * Real.sqrt z * Real.sqrt K) ≤ ε := by
  let a := (ε / 3) ^ 2 / (2 * Real.sqrt K)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a^2, by positivity, fun z hz => ?_⟩
  calc
    _ ≤ 3 * Real.sqrt (2 * Real.sqrt (a^2) * Real.sqrt K) := by gcongr
    _ = ε := by
      rw [Real.sqrt_sq ha.le, mul_comm 2 a, mul_assoc, show a * (2 * Real.sqrt K) =
        (ε / 3) ^ 2 from div_mul_cancel₀ _ (by positivity), Real.sqrt_sq (by positivity)]
      ring

/-- A uniform finite-volume estimate with true Gaussian noise. The
number of cells can be fixed once a partition of the required spatial
resolution has been chosen. -/
theorem exists_cell_estimate (ν : CriticalState) {B d ε : ℝ}
    (hB : 1 ≤ B) (hd : 0 < d) (he : 0 < ε) :
    ∃ δ R₀ : ℝ, 0 < δ ∧ 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∀ {I : Type u} [Fintype I] (x : I → Site), Function.Injective x →
        (Fintype.card I : ℝ) ≤ B * R^3 → ∀ᶠ D : Finset Site in atTop,
        ∀ (a : I → ↥D), (∀ i, (a i).val = x i) →
        ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
          [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (w : I → E),
        Signal.Orthogonal w → ∀ t : ℝ, (∀ i, ‖w i‖ = t) → 0 < t → t^2 ≤ d / varianceScale ν R →
        ∀ {κ : Type w} [Fintype κ] [DecidableEq κ] (π : I → κ), Function.Surjective π →
        (∀ i k, π k = π i → (latticeRadius (x i - x k) : ℝ) ≤ δ * R) →
        ∀ (o : Site) (r s : ℕ), r < s → ∀ L : ℝ, (∀ g : ↥D → ℝ, bandCost D o r s g ≤ L) →
        ∀ (A H : Finset ↥D), A ⊆ inside D o r → H ⊆ outside D o s →
        ∀ u v : (↥D → Bool) → ℝ, SpinLocal A u → SpinLocal H v →
        (∀ σ, |u σ| ≤ 1) → (∀ σ, |v σ| ≤ 1) →
        |(∑ σ, Gibbs.gridPrior D σ * u σ * v σ) -
          ∫ y, posteriorProduct (Gibbs.gridPrior D) (readout π t (Gibbs.spin a)) u v y
            ∂stdGaussian (EuclideanSpace ℝ κ)| ≤
          Real.exp L * (∫ g, bandCost D o r s g ∂fieldLaw a w) + ε := by
  obtain ⟨K, hK, hm⟩ := Gibbs.exists_grid_second_moment_volume.{u,v} ν hB hd (Real.sqrt 2)
  obtain ⟨η, hη, hη'⟩ := choose_error hK he
  obtain ⟨δ, R₀, hδ, hR₀, h⟩ := exists_overlap_modulus.{u,v,w} ν
    (zero_lt_one.trans_le hB) hd hη
  refine ⟨δ, R₀, hδ, hR₀, ?_⟩
  intro R hR I _ x hx hn
  filter_upwards [h R hR x hx hn] with D hD
  intro a ha E _ _ _ _ _ w hw t ht ht' hdose κ _ _ π hπ hcell o r s hrs L hL A H hA hH u v hu hv hu' hv'
  have hinj : Function.Injective a := fun i j e => hx ((ha i).symm.trans
    ((congrArg Subtype.val e).trans (ha j)))
  have hg := hm R (hR₀.trans hR) a hinj hn w hw
    (fun i => by rw [ht]; exact hdose)
  refine (Transfer.pairing_gap_cells a hπ hw ht ht' hrs hA hH hu hv hu' hv' hL hg).trans ?_
  exact add_le_add le_rfl (hη' _ (hD a ha w hw t ht hdose π hcell))

end UniqueCFT.Sharp

end
