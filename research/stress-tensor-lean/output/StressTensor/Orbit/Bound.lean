module

public import StressTensor.Orbit.Square
public import StressTensor.Orbit.Integral
import Mathlib.MeasureTheory.Integral.Pi

/-! Uniform second moments for arbitrary orbit pairs on separated boxes.
The argument is under the physical lattice law, with arbitrary samplers. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open MeasureTheory Filter UniqueCFT UniqueCFT.Sampling QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {k : ℕ} {β C δ R : ℝ} {ν : CriticalState} {p : NormalizationTest}
    {mesh : ℕ → ℝ} {μ : FieldLaw} {K : CorrelationKernel} {b : Branch k}
    {W : Config 2 k → ℝ}

abbrev doubleVolume (R : ℝ) (k : ℕ) :=
  (configurationVolume R k).prod (configurationVolume R k)

theorem pair_grouping (R : ℝ) (k : ℕ) :
    MeasurePreserving (fun z : Config 2 k × Config 2 k => fun i => (z.1 i, z.2 i))
      (doubleVolume R k) (Measure.pi fun _ : Fin k => (localVolume R).prod (localVolume R)) :=
  (measurePreserving_arrowProdEquivProdArrow (Point 2) (Point 2) (Fin k)
    (fun _ => localVolume R) (fun _ => localVolume R)).symm

theorem double_ae (R : ℝ) (k : ℕ) :
    ∀ᵐ z ∂doubleVolume R k, ∀ i, z.1 i ≠ z.2 i ∧ ‖z.1 i‖ ≤ R ∧ ‖z.2 i‖ ≤ R := by
  have ht : ∀ᵐ w ∂(Measure.pi fun _ : Fin k => (localVolume R).prod (localVolume R)),
      ∀ i, (w i).1 ≠ (w i).2 ∧ ‖(w i).1‖ ≤ R ∧ ‖(w i).2‖ ≤ R :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin k => (localVolume R).prod (localVolume R)) i).ae (ae_pair R)
  exact (pair_grouping R k).quasiMeasurePreserving.ae ht

private theorem weight_integrable (hβ : β < 3 / 2) (δ R : ℝ) :
    Integrable (fun z : Point 2 × Point 2 => (δ ^ (-β) + ‖z.2 - z.1‖ ^ (-β)) ^ 2)
      ((localVolume R).prod (localVolume R)) := by
  have hi := integrable_difference_rpow (by linarith : 2 * β < 3) R
  refine ((integrable_const (2 * (δ ^ (-β)) ^ 2)).add (hi.const_mul 2)).mono'
    (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  refine Eventually.of_forall fun z => ?_
  simp only [Real.norm_eq_abs, Pi.add_apply]
  have he : ‖z.2-z.1‖ ^ (-(2*β)) = (‖z.2-z.1‖ ^ (-β)) ^ 2 := by
    rw [← Real.rpow_mul_natCast (norm_nonneg _)]
    congr 1
    norm_num
    ring
  rw [he, abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (δ ^ (-β) - ‖z.2-z.1‖ ^ (-β))]

theorem product_weight_integrable (hβ : β < 3 / 2) (δ R : ℝ) (k : ℕ) :
    Integrable (fun z => ∏ i, weight δ β z.1 z.2 i ^ 2) (doubleVolume R k) := by
  have h := Integrable.fintype_prod (μ := fun _ : Fin k => (localVolume R).prod (localVolume R))
    (f := fun _ (z : Point 2 × Point 2) => (δ ^ (-β) + ‖z.2 - z.1‖ ^ (-β)) ^ 2)
    (fun _ => weight_integrable hβ δ R)
  exact (pair_grouping R k).integrable_comp_of_integrable h

theorem integral_average_sq (ν : CriticalState) (p : NormalizationTest) {a : ℝ} (P : Grid a)
    (R : ℝ) (b : Branch k) (hW : Measurable W) {D : ℝ} (hD : ∀ x, |W x| ≤ D) :
    (∫ σ, average ν p P b R W σ ^ 2 ∂ν.val.toMeasure) =
      ∫ z, W z.1 * W z.2 * (∫ σ, density ν p P b z.1 σ * density ν p P b z.2 σ
        ∂ν.val.toMeasure) ∂doubleVolume R k := by
  have hd (z : Config 2 k × Config 2 k) : |W z.1 * W z.2| ≤ D * D := by
    rw [abs_mul]
    exact mul_le_mul (hD _) (hD _) (abs_nonneg _) ((abs_nonneg _).trans (hD z.1))
  simp only [sq, average_eq_sample, sample_pair]
  rw [integral_sample ν p a (W := fun z : Config 2 k × Config 2 k => W z.1 * W z.2) (measurable_sites_pair (measurable_sites b P) (measurable_sites b P))
    ((hW.comp measurable_fst).mul (hW.comp measurable_snd)) hd]
  simp only [density, indexedDensity, spinProduct, Fintype.prod_sum_type,
    Sum.elim_inl, Sum.elim_inr]

/-- The bound does not depend on the mesh or on the choice of any sampler. -/
theorem average_sq_bound (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) (hR : 0 < R) (hb : Gap W b δ) (hδ : 0 < δ)
    (hW : Measurable W) {D : ℝ} (hD : ∀ x, |W x| ≤ D) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ n in atTop, ∀ P : Grid (mesh n),
      (∫ σ, average ν p P b R W σ ^ 2 ∂ν.val.toMeasure) ≤ L := by
  obtain ⟨β,C,hβ,hβ',hC,hp⟩ := pair_bound (ν := ν) hμ hK
    (show 0 < 2 * R by positivity)
  let G (z : Config 2 k × Config 2 k) :=
    D ^ 2 * (wickFactor (k*2) C * ∏ i, weight δ β z.1 z.2 i ^ 2)
  have hc : 0 ≤ wickFactor (k * 2) C := wickFactor_nonneg hC.le
  have hG (z) : 0 ≤ G z := by unfold G; positivity
  have hi : Integrable G (doubleVolume R k) :=
    ((product_weight_integrable hβ' δ R k).const_mul _).const_mul _
  refine ⟨∫ z, G z ∂doubleVolume R k, integral_nonneg hG, ?_⟩
  filter_upwards [hp] with n hn
  intro P
  rw [integral_average_sq _ _ _ _ _ hW hD]
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_integral_norm _)
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hi
  filter_upwards [double_ae R k] with z hz
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  by_cases hx : W z.1 = 0
  · simpa [hx] using hG z
  by_cases hy : W z.2 = 0
  · simpa [hy] using hG z
  have hd : |W z.1| * |W z.2| ≤ D^2 := by
    rw [sq]
    exact mul_le_mul (hD _) (hD _) (abs_nonneg _) ((abs_nonneg _).trans (hD z.1))
  exact mul_le_mul hd (double_bound (zero_le_one.trans hβ.le) hC.le P hn hb hδ hx hy
    (fun i => (hz i).1) (fun i => (hz i).2.1) (fun i => (hz i).2.2))
      (abs_nonneg _) (sq_nonneg _)

end StressTensor.Orbit
end
