module

public import StressTensor.Orbit.Place
public import StressTensor.Route.Polynomial.Chamber

/-! At zero displacement the four ordered pairs are exactly one
common-orbit lattice reading, including the normalization. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT.Sampling
open QFTModel.Ising3D StressTensor.Separation StressTensor.Route

variable {a R B : ℝ} {f : Point 2 → ℝ}
    (ν : CriticalState) (p : NormalizationTest) (P : Grid a) (d : Fin 4)

theorem placed_integrable (g h : Fin 4) (R : ℝ) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ B) (u : Shift) (σ : SpinConfiguration) :
    Integrable (fun x => f x * spinProduct ν p a (pairSites P g h u x) σ)
      (localVolume R) := by
  have hm := measurable_product ν p a (measurable_pairSites P g h u) hf
  refine Integrable.of_bound
    (hm.comp ((measurable_const (a := σ)).prodMk measurable_id)).aestronglyMeasurable
    (B * (1 / |normalization ν p a|)^2) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_product,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (hb x) (sq_nonneg _)

theorem sum_placed (R : ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (σ : SpinConfiguration) :
    (∑ g : Fin 4, placed ν p P g (op g d) R f 0 σ) =
      orbitAverage ν p P R ![d] (fun x => f (x 0)) σ := by
  unfold placed sample
  rw [← integral_finsetSum _ (fun g _ => placed_integrable ν p P g (op g d) R hf hb 0 σ),
    ← (measurePreserving_funUnique (localVolume R) (Fin 1)).integral_comp']
  unfold orbitAverage
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (∑ g : Fin 4, f (x 0) * spinProduct ν p a
    (pairSites P g (op g d) 0 (x 0)) σ) = _
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero,orbitReading, Finset.sum_div,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [spinProduct,Fin.prod_univ_two,pairSites,Matrix.cons_val_zero,
    Matrix.cons_val_one,Pi.zero_apply,add_zero,reflectedGrid_act,div_mul_div_comm,sq]

end StressTensor.Orbit
end
