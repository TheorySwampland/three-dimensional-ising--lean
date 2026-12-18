module

public import StressTensor.Color.Representation
import Mathlib.Tactic.Ring

/-! Integration of the paired Fourier cancellation on separated chamber
windows. Each individual branch is integrable by the representation
hypothesis. No global estimate across collisions is needed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Color

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial UniqueCFT.Sampling
open StressTensor.Cone StressTensor.Separation StressTensor.ParityBridge

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ t R : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ} {hcf : IsConformalField μ Δ}
    {x y : Space μ} {n : ℕ} {c : Fin n → Fin 4} {f : Fin n → RealTest} {E : MatrixElement}

def factor (c σ : Fin n → Fin 4) : ℝ := ∏ i, weight (c i) (σ i)

theorem word_expansion (c : Fin n → Fin 4) (f : Fin n → RealTest) (ω : TemperedField) :
    word c f ω = ∑ σ : Fin n → Fin 4, factor c σ * ∏ i, ω (image (σ i) (f i)) := by
  simp only [word, reading, test, map_sum, map_smul, smul_eq_mul]
  rw [Fintype.prod_sum (κ := fun _ : Fin n => Fin 4)]
  simp only [Finset.prod_mul_distrib, factor]

theorem sandwich_expansion (hy : Lowest hμ hcf y) (t : ℝ) (x : Space μ)
    (c : Fin n → Fin 4) (f : Fin n → RealTest) :
    sandwich hcf.1 t x y (word c f) =
      ∑ σ : Fin n → Fin 4, factor c σ *
        sandwich hcf.1 t x y (fun ω => ∏ i, ω (image (σ i) (f i))) := by
  let X := move hcf.1 t x.val
  have hw (ω : TemperedField) :
      X ω * (word c f ω * y.val ω) = ∑ σ : Fin n → Fin 4, factor c σ *
        (X ω * ((∏ i, ω (image (σ i) (f i))) * y.val ω)) := by
    rw [word_expansion, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  unfold sandwich
  change (∫ ω, X ω * (word c f ω * y.val ω) ∂μ.toMeasure) = _
  simp_rw [hw]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, X]
  · intro σ _
    exact ((Lp.memLp X).integrable_mul (lowest_product hy
      (UniqueCFT.field_product_memLp hμ (fun i => image (σ i) (f i))))).const_mul _

theorem weighted_zero (he : Separation.Symmetric E) (hs : separated E) (hc : Paired c)
    (hf : ∀ i, Probe (f i))
    (hd : ∀ i j, i ≠ j → Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j)))
    (z : Config 2 n) :
    (∑ σ : Fin n → Fin 4, factor c σ * branch E f σ z) = 0 := by
  by_cases hz : ∀ i, z i ∈ tsupport ⇑(f i)
  · have h := fourier_zero he hs hc (fun i => (hf i).chamber _ (hz i)) (apart_of_probe hf hd hz)
    calc
      _ = (∏ i, f i (z i)) * ∑ σ : Fin n → Fin 4, (∏ i, weight (c i) (σ i)) *
          E (List.ofFn (fun i => act (σ i) (z i))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
      _ = 0 := by rw [h, mul_zero]
  obtain ⟨i, hi⟩ := not_forall.mp hz
  have hz' : f i (z i) = 0 := by_contra fun h => hi (subset_tsupport _ h)
  have hp : (∏ j, f j (z j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz'
  simp only [branch, hp, zero_mul, mul_zero, Finset.sum_const_zero]

theorem integrated_zero (he : Separation.Symmetric E) (hs : separated E) (hc : Paired c)
    (hf : ∀ i, Probe (f i))
    (hd : ∀ i j, i ≠ j → Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j)))
    (hi : ∀ σ, Integrable (branch E f σ) (configurationVolume R n)) :
    (∑ σ : Fin n → Fin 4, factor c σ *
      ∫ z, branch E f σ z ∂configurationVolume R n) = 0 := by
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun σ _ => (hi σ).const_mul (factor c σ))]
  simp_rw [weighted_zero he hs hc hf hd, integral_zero]

/-- Every paired word with disjoint annular probes vanishes if its
matrix element has the separated pairing cancellation. -/
theorem sandwich_zero (hy : Lowest hμ hcf y) (hr : Represents hcf.1 t x y E R)
    (he : Separation.Symmetric E) (hs : separated E) (hc : Paired c)
    (hf : ∀ i, Probe (f i))
    (hΩ : ∀ i, tsupport ⇑(f i) ⊆ outside (Real.exp (-t)) ∩ inside 1)
    (hd : ∀ i j, i ≠ j → Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j))) :
    sandwich hcf.1 t x y (word c f) = 0 := by
  have h (σ : Fin n → Fin 4) := hr f hf hΩ hd σ (selected_disjoint hf hd σ)
  rw [sandwich_expansion hy]
  refine Eq.trans ?_ (integrated_zero he hs hc hf hd (fun σ => (h σ).1))
  exact Finset.sum_congr rfl fun σ _ => congrArg (factor c σ * ·) (h σ).2

end StressTensor.Color
end
