module

public import StressTensor.Route.Polynomial.Regular
public import StressTensor.Route.Polynomial.Regular.Window

/-! A regularized orbit pair is an exact average over two displaced
lattice sites. The same grid is used at every displacement. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open MeasureTheory Filter QFTInfra.Foundation UniqueCFT UniqueCFT.Sampling
open QFTModel.Ising3D StressTensor.Separation

variable {a B : ℝ} (ν : CriticalState) (p : NormalizationTest) (P : Grid a)
    (g h : Fin 4) (R : ℝ) (f : Point 2 → ℝ)

theorem measurable_pairSites_shift :
    Measurable (fun z : Point 2 × Shift => pairSites P g h z.2 z.1) :=
  Measurable.of_eval fun i => (reflectedGrid P (![g,h] i)).measurable.comp
    (((continuous_act (![g,h] i)).measurable.comp measurable_fst).add
      ((measurable_pi_apply i).comp measurable_snd))

theorem measurable_placed_shift (hf : Measurable f) :
    Measurable (fun z : Shift × SpinConfiguration => placed ν p P g h R f z.1 z.2) := by
  have hs : Measurable (fun z : (Shift × SpinConfiguration) × Point 2 =>
      pairSites P g h z.1.1 z.2) :=
    (measurable_pairSites_shift P g h).comp
      (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
  have hm : Measurable (fun z : (Shift × SpinConfiguration) × Point 2 =>
      f z.2 * spinProduct ν p a (pairSites P g h z.1.1 z.2) z.1.2) := by
    refine (hf.comp measurable_snd).mul (Finset.measurable_prod _ fun i _ => ?_)
    exact (spin_measurable.comp ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp hs))).div_const _
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := localVolume R)).measurable

theorem abs_placed_le (hb : ∀ x, |f x| ≤ B) (u : Shift) (σ : SpinConfiguration) :
    |placed ν p P g h R f u σ| ≤
      ∫ _x : Point 2, B * (1 / |normalization ν p a|) ^ 2 ∂localVolume R := by
  rw [placed, sample, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrable_const _) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_product, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (hb x) (sq_nonneg _)

variable (r : Seed) (t : ℝ) (ht : 0 < t)

private theorem displacement_integrable (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (σ : SpinConfiguration) :
    Integrable (Function.uncurry fun x e => f x * (seedWeight r e *
      spinProduct ν p a (pairSites P g h (t • e) x) σ))
      ((localVolume R).prod (configurationVolume 1 2)) := by
  have hs : Measurable (fun z : Point 2 × Shift => pairSites P g h (t • z.2) z.1) :=
    (measurable_pairSites_shift P g h).comp
      (measurable_fst.prodMk ((measurable_const (a := t)).smul measurable_snd))
  have hm : Measurable (fun z : Point 2 × Shift => f z.1 * (seedWeight r z.2 *
      spinProduct ν p a (pairSites P g h (t • z.2) z.1) σ)) := by
    refine (hf.comp measurable_fst).mul (((seedWeight_measurable r).comp
      measurable_snd).mul (Finset.measurable_prod _ fun i _ => ?_))
    exact (spin_measurable.comp ((measurable_const (a := σ)).prodMk
      ((measurable_pi_apply i).comp hs))).div_const _
  refine Integrable.of_bound hm.aestronglyMeasurable
    (B * (‖r.test.toBoundedContinuousFunction‖ ^ 2 * (1 / |normalization ν p a|) ^ 2))
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, Function.uncurry, abs_mul, abs_mul, abs_product, Fintype.card_fin]
  exact mul_le_mul (hb _) (mul_le_mul_of_nonneg_right (seedWeight_bound r _) (sq_nonneg _))
    (by positivity) ((abs_nonneg _).trans (hb z.1))

theorem regular_eq_integral_placed (ν : CriticalState) (p : NormalizationTest) {a : ℝ}
    (P : Grid a) (r : Seed) (t : ℝ) (ht : 0 < t) (g h : Fin 4) (R : ℝ)
    (f : Point 2 → ℝ) (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (σ : SpinConfiguration) :
    regular ν p P r t ht g h R f σ =
      ∫ e, seedWeight r e * placed ν p P g h R f (t • e) σ ∂configurationVolume 1 2 := by
  refine Eq.trans ?_ (Eq.trans (integral_integral_swap
    (displacement_integrable ν p P g h R f r t hf hb σ)) ?_)
  · unfold regular
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_ball R] with x hx
    rw [paired_displacement ν p P r t ht g h x hx σ, integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun e => ?_)
  dsimp only [placed, sample]
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => mul_left_comm _ _ _)

end StressTensor.Orbit
end
