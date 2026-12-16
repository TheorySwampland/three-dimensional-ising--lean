module

public import UniqueCFT.Lattice.Sharp.Discarded
public import UniqueCFT.Lattice.Sharp.Modulus
public import UniqueCFT.Lattice.Observation.Grid
public import NonGaussianQFT.Grid.Limit

/-!
# Discarded overlaps in a finite free domain

Choose the physical resolution of the observation cells independently
of the lattice spacing. For each finite list of sites, take the free
boundary exhaustion only after selecting the sites and their cells.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sharp

open Filter
open scoped Topology
open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT.Observation UniqueCFT.Overlap
open IsingI.Harnack (coupling)

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem pairKernel_grid {D : Finset Site} (a : ι → ↥D) (i j : ι) :
    pairKernel (Gibbs.gridPrior D) (Gibbs.spin a) i j = G D (a i).val (a j).val := by
  rw [← IsingI.Harnack.grid_correlation D (a i) (a j)]
  simp only [pairKernel, Gibbs.gridPrior, Gibbs.prior, Gibbs.spin, DSS.correlation, DSS.average,
    div_mul_eq_mul_div, ← Finset.sum_div, mul_assoc]
  congr! 3

theorem exists_finite_row_modulus (ν : CriticalState) {B ε : ℝ} (hB : 0 < B) (he : 0 < ε) :
    ∃ d R₀ : ℝ, 0 < d ∧ 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∀ {I : Type*} [Fintype I] (x : I → Site), Function.Injective x →
        (Fintype.card I : ℝ) ≤ B * R^3 → ∀ᶠ D : Finset Site in atTop,
        ∀ i k, (latticeRadius (x i - x k) : ℝ) ≤ d * R →
        (∑ j, (G D (x i) (x j) - G D (x k) (x j))^2) ≤
          ε * R^3 * axialCorrelation ν ⌊R⌋₊ ^ 2 := by
  obtain ⟨d, R₀, hd, hR₀, h⟩ := exists_row_modulus ν hB (half_pos he)
  refine ⟨d, R₀, hd, hR₀, ?_⟩
  intro R hR I _ x hx hcard
  have hr := zero_lt_one.trans_le (hR₀.trans hR)
  have hq := axial_pos ν R
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro k
  by_cases hik : (latticeRadius (x i - x k) : ℝ) ≤ d * R
  · have hh := h R hR x hx hcard i k hik
    have hu := hh.trans_lt (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right (half_lt_self he) (pow_pos hr 3)) (sq_pos_of_pos hq))
    have ht := tendsto_finsetSum Finset.univ fun j _ =>
      ((tendsto_G ν (x i) (x j)).sub (tendsto_G ν (x k) (x j))).pow 2
    exact (ht.eventually_lt_const hu).mono fun _ hl _ => hl.le
  · exact Eventually.of_forall fun _ h' => (hik h').elim

private theorem scale_overlap {ν : CriticalState} {a d R B ε : ℝ}
    (hd : 0 < d) (hR : 0 < R) (hB : 0 < B) (he : 0 < ε)
    (hn : (Fintype.card ι : ℝ) ≤ B * R^3) (ha : a^2 ≤ d / varianceScale ν R) :
    a^4 * (Fintype.card ι : ℝ) *
      (ε / (d^2 * B) * R^3 * axialCorrelation ν ⌊R⌋₊ ^ 2) ≤ ε := by
  have hq := axial_pos ν R
  calc
    _ ≤ (d / varianceScale ν R)^2 * (B * R^3) *
        (ε / (d^2 * B) * R^3 * axialCorrelation ν ⌊R⌋₊ ^ 2) := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
      gcongr
    _ = _ := by unfold varianceScale; field_simp

/-- The scale and resolution constants depend only on the desired
error, the volume in physical units and the dose bound. -/
theorem exists_overlap_modulus (ν : CriticalState) {B d ε : ℝ}
    (hB : 0 < B) (hd : 0 < d) (he : 0 < ε) :
    ∃ δ R₀ : ℝ, 0 < δ ∧ 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∀ {I : Type*} [Fintype I] (x : I → Site), Function.Injective x →
        (Fintype.card I : ℝ) ≤ B * R^3 → ∀ᶠ D : Finset Site in atTop,
        ∀ (a : I → ↥D), (∀ i, (a i).val = x i) →
        ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : I → E),
        Signal.Orthogonal v → ∀ t : ℝ, (∀ i, ‖v i‖ = t) → t^2 ≤ d / varianceScale ν R →
        ∀ {K : Type*} [DecidableEq K] (π : I → K),
        (∀ i k, π k = π i → (latticeRadius (x i - x k) : ℝ) ≤ δ * R) →
        overlapError (Gibbs.gridPrior D) (Signal.linear v (Gibbs.spin a))
          (Signal.linear v (smooth π (Gibbs.spin a))) ≤ ε := by
  obtain ⟨δ, R₀, hδ, hR₀, h⟩ := exists_finite_row_modulus ν hB
    (show 0 < ε / (d^2 * B) by positivity)
  refine ⟨δ, R₀, hδ, hR₀, ?_⟩
  intro R hR I _ x hx hn
  filter_upwards [h R hR x hx hn] with D hrow
  intro a ha E _ _ v hv t ht hdose K _ π hπ
  refine le_trans (discarded_overlap_le π _ _ hv ht ?_)
    (scale_overlap hd (zero_lt_one.trans_le (hR₀.trans hR)) hB he hn hdose)
  intro i k hik
  simp only [pairKernel_grid, ha]
  exact hrow i k (hπ i k hik)

end UniqueCFT.Sharp

end
