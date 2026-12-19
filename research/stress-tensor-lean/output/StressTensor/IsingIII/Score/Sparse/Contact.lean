module

public import StressTensor.IsingIII.Score.Sparse.Definition
import StressTensor.Agreement.Expansion
import NonzeroQFT.Magnetization
import Mathlib.Tactic.Ring

/-! The spin degree of a product of compactly smeared magnetic readings
is at most the number of factors. A single stress insertion has no separation
condition, even at magnetic sites that occur repeatedly in this expansion. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score.Sparse

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rawMagnetization_apply_eq_tsum)
open scoped Topology

/-- Each choice of one lattice site per magnetic test gives one monomial.
No distinctness condition is imposed on those sites. -/
theorem magnetic_product_mem (z : ℝ → NormalizationFactor) {a : ℝ} (ha : 0 < a)
    {m : ℕ} (f : Fin m → RealTest) (hf : IsCompactFamily f) :
    (fun σ => ∏ i, (z a : ℝ) * rawMagnetization a σ (f i)) ∈ spinPolynomials m := by
  classical
  obtain ⟨S, hS⟩ := Agreement.finite_magnetic ha hf
  let c (i : Fin m) (x : Site) := (z a : ℝ) * a ^ 3 * f i (latticePoint a x)
  have he (σ : SpinConfiguration) (i : Fin m) :
      (z a : ℝ) * rawMagnetization a σ (f i) = ∑ x ∈ S i, c i x * spinValue σ x := by
    have hraw : rawMagnetization a σ (f i) =
        ∑' x, a ^ 3 * spinValue σ x * f i (latticePoint a x) :=
      rawMagnetization_apply_eq_tsum ha σ (f i)
    rw [hraw, tsum_eq_sum (s := S i) (fun x hx => by rw [hS i x hx, mul_zero]), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold c
    ring
  have hp : (fun σ => ∏ i, (z a : ℝ) * rawMagnetization a σ (f i)) =
      ∑ q ∈ Fintype.piFinset S,
        (∏ i, c i (q i)) • (fun σ => ∏ i, spinValue σ (q i)) := by
    funext σ
    simp only [he, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.prod_univ_sum (κ := fun _ : Fin m => Site)]
    exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib
  rw [hp]
  refine (spinPolynomials m).sum_mem fun q _ => (spinPolynomials m).smul_mem _ ?_
  exact Submodule.subset_span ⟨m, le_rfl, q, rfl⟩

variable {ν : CriticalState} {ℓ : ℝ × ℝ} {r : ℝ → ℕ} {W : Weight}

/-- The threshold depends only on the degree. It works for all magnetic
units, all compact test families and all tensor windows simultaneously. -/
theorem Matches.contact_uniform (h : Matches ν ℓ r W) (m : ℕ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ (z : ℝ → NormalizationFactor) (f : Fin m → RealTest),
      IsCompactFamily f → ∀ H : Point 2 → Tensor,
      (∑' x : Site, ∫ σ, contract (template ℓ W a σ x) (H (latticePoint a x)) *
        (∏ i, (z a : ℝ) * rawMagnetization a σ (f i)) ∂ν.val.toMeasure) =
        smearedMoment ν z ℓ a H f := by
  filter_upwards [self_mem_nhdsWithin, h m] with a ha hm z f hf H
  apply tsum_congr
  intro x
  have hs : Apart (r a) (fun _ : Fin 1 => x) := fun i j hij => (hij (Subsingleton.elim i j)).elim
  simpa only [Fin.prod_univ_one, contract_comm (H _)] using
    hm 1 (fun _ => x) hs (fun _ => H (latticePoint a x)) _ (magnetic_product_mem z ha f hf)

/-- Exact agreement with the original smeared moment, including contacts. -/
theorem Matches.contact (h : Matches ν ℓ r W) (z : ℝ → NormalizationFactor)
    (m : ℕ) (f : Fin m → RealTest) (hf : IsCompactFamily f) (H : Point 2 → Tensor) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ),
      (∑' x : Site, ∫ σ, contract (template ℓ W a σ x) (H (latticePoint a x)) *
        (∏ i, (z a : ℝ) * rawMagnetization a σ (f i)) ∂ν.val.toMeasure) =
        smearedMoment ν z ℓ a H f :=
  (h.contact_uniform m).mono fun _ ha => ha z f hf H

end StressTensor.IsingIII.Score.Sparse
end
