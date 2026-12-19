module

public import StressTensor.IsingIII.RadialSpin.Odd.Density.Exchange
public import StressTensor.Color.Iteration

/-! Integrate a fixed-radius magnetic product against an exterior
square-integrable record. At fixed radius the bounds on the magnetic
points are uniform in their centers, also outside the test supports. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd.Density

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Signed (clip clip_abs)
open UniqueCFT (continuous_productWeight productWeight)
open Shear.Element (point point_bound)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r : ℝ} {n : ℕ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) {u : Space μ} {F : Ambient μ} {f : Fin n → RealTest}

private theorem uniform_bound (hu : Mode hs Δ u) (F : Ambient μ) (r : ℝ) (n : ℕ) :
    ∃ M : ℝ, ∀ (k : ℕ) (y : Config 2 n),
      ‖∫ ω, clip k (F ω) * ∏ i, point hμ hs u (y i) r ω ∂μ.toMeasure‖ ≤ M := by
  obtain ⟨C, _, hC⟩ := point_bound hμ hs hu r
  have hi : Integrable (fun ω => |F ω| * C^n) μ.toMeasure :=
    ((Lp.memLp F).integrable (by norm_num)).abs.mul_const _
  refine ⟨_, fun k y => norm_integral_le_of_norm_le hi ?_⟩
  have hb := bounded_product_bound (μ := μ) Finset.univ (fun i => point hμ hs u (y i) r)
    (fun _ => C) (fun i => hC (y i))
  filter_upwards [hb] with ω hω
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (clip_abs _ _) (by simpa using hω) (abs_nonneg _) (abs_nonneg _)

theorem integral_eq (hu : Mode hs Δ u) (hb : Color.Reads (point hμ hs u)) (hr : 0 < r)
    (hc : ∀ i, HasCompactSupport ⇑(f i)) (hd : Color.Spaced f r)
    (hl : ∀ i, ∀ z ∈ tsupport ⇑(f i), F ∈ localSpace μ (outsideAt z r)) :
    (∫ ω, F ω * ∏ i, ω (f i) ∂μ.toMeasure) =
      ∫ y : Config 2 n, (∏ i, f i (y i)) *
        ∫ ω, F ω * ∏ i, point hμ hs u (y i) r ω ∂μ.toMeasure := by
  obtain ⟨M, hM⟩ := uniform_bound hμ hs hu F r n
  have hi : Integrable (productWeight f) volume := by
    apply (continuous_productWeight f).integrable_of_hasCompactSupport
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi (fun i => (hc i).isCompact)) ?_
    intro y hy i _
    exact subset_tsupport _ (Finset.prod_ne_zero_iff.mp (Function.mem_support.mp hy) i
      (Finset.mem_univ _))
  have he (k : ℕ) : Color.ExteriorAt μ (fun ω => clip k (F ω)) f r :=
    fun i z hz => (clip_continuous k).comp_aestronglyMeasurable
      (mem_lpMeas_iff_aestronglyMeasurable.mp (hl i z hz))
  refine tendsto_nhds_unique (clip_pair_limit F (UniqueCFT.field_product_memLp hμ f)) ?_
  refine Tendsto.congr (fun k =>
    (Color.fixed_equality hμ hs hu hb hr hc hd (clip_reading F k) (he k)).symm) ?_
  refine tendsto_integral_of_dominated_convergence _ (fun k =>
    (Color.fixed_integrable hμ hs hu (clip_reading F k) r hc).aestronglyMeasurable)
    (hi.abs.mul_const M) ?_ ?_
  · intro k
    refine .of_forall fun y => ?_
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM k y) (abs_nonneg _)
  exact .of_forall fun y => (clip_pair_limit F (product_memLp hμ hs hu y r)).const_mul _

end StressTensor.IsingIII.RadialSpin.Odd.Density
