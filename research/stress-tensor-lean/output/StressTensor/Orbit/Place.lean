module

public import StressTensor.Orbit.Moving
public import StressTensor.Orbit.Integral

/-! A two-point orbit reading with an independent translation of each slot.
Its second moment uses two independent physical centers. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT UniqueCFT.Sampling
open QFTModel.Ising3D StressTensor.Separation

abbrev Shift := Config 2 2

variable {a R B : ℝ} {f : Point 2 → ℝ}

def pairSites (P : Grid a) (g h : Fin 4) (u : Shift)
    (x : Point 2) (i : Fin 2) : Site :=
  (reflectedGrid P (![g,h] i)).site (act (![g,h] i) x + u i)

theorem measurable_pairSites (P : Grid a) (g h : Fin 4) (u : Shift) :
    Measurable (pairSites P g h u) :=
  Measurable.of_eval fun i => (reflectedGrid P (![g,h] i)).measurable.comp
    ((continuous_act (![g,h] i)).add continuous_const).measurable

def placed (ν : CriticalState) (p : NormalizationTest) (P : Grid a)
    (g h : Fin 4) (R : ℝ) (f : Point 2 → ℝ) (u : Shift) (σ : SpinConfiguration) : ℝ :=
  sample ν p a (localVolume R) f (pairSites P g h u) σ

def crossPlan (g h : Fin 4) (u v : Shift) : Plan 2 (2 * 2) where
  leg := finProdFinEquiv.symm.toEmbedding
  mirror j := ![g,h] (finProdFinEquiv.symm j : PairLabel 2).2
  shift j := ![u,v] (finProdFinEquiv.symm j : PairLabel 2).1
    (finProdFinEquiv.symm j : PairLabel 2).2

def crossGrid (P : Grid a) (g h : Fin 4) (i : Fin (2 * 2)) : Grid a :=
  reflectedGrid P (![g,h] (finProdFinEquiv.symm i : PairLabel 2).2)

def crossWeight (f : Point 2 → ℝ) (x : Config 2 2) := f (x 0) * f (x 1)

theorem crossWeight_measurable (hf : Measurable f) :
    Measurable (crossWeight f) :=
  (hf.comp (measurable_pi_apply 0)).mul (hf.comp (measurable_pi_apply 1))

theorem crossWeight_bound (hb : ∀ x, |f x| ≤ B) (x : Config 2 2) :
    |crossWeight f x| ≤ B * B := by
  rw [crossWeight, abs_mul]
  exact mul_le_mul (hb _) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (hb 0))

variable (ν : CriticalState) (p : NormalizationTest) (P : Grid a)
    (g h : Fin 4) (R : ℝ) (u v : Shift)

theorem placed_mul (f : Point 2 → ℝ) (σ : SpinConfiguration) :
    placed ν p P g h R f u σ * placed ν p P g h R f v σ =
    sample ν p a (configurationVolume R 2) (crossWeight f)
      ((crossPlan g h u v).sampleSites (crossGrid P g h)) σ := by
  unfold placed sample
  rw [← integral_prod_mul,
    ← (measurePreserving_finTwoArrow (localVolume R)).integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change f (x 0) * spinProduct ν p a (pairSites P g h u (x 0)) σ *
    (f (x 1) * spinProduct ν p a (pairSites P g h v (x 1)) σ) = _
  rw [mul_mul_mul_comm]
  refine congrArg (crossWeight f x * ·) ?_
  let e : PairLabel 2 ≃ Fin (2 * 2) := finProdFinEquiv
  let b := fun j => spinValue σ ((crossPlan g h u v).sampleSites (crossGrid P g h) x j) /
    normalization ν p a
  change _ = ∏ j, b j
  rw [← Fintype.prod_equiv e (fun i => b (e i)) b (fun _ => rfl),
    Fintype.prod_prod_type, Fin.prod_univ_two]
  simp only [b, e, Plan.sampleSites, crossGrid, crossPlan, Plan.loc, Plan.vertex,
    Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
  rfl

theorem integrable_placed_mul (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    Integrable (fun σ => placed ν p P g h R f u σ * placed ν p P g h R f v σ)
      ν.val.toMeasure := by
  simp_rw [placed_mul]
  exact integrable_sample _ _ _ (Plan.sample_measurable _ _)
    (crossWeight_measurable hf) (crossWeight_bound hb)

def crossDensity (f : Point 2 → ℝ) (x : Config 2 2) : ℝ :=
  crossWeight f x * spinMomentDensity ν p a
    ((crossPlan g h u v).sampleSites (crossGrid P g h) x)

theorem integrable_crossDensity (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    Integrable (crossDensity ν p P g h u v f) (configurationVolume R 2) := by
  unfold crossDensity
  simpa only [indexedDensity_fin] using
    integrable_density ν p a (ρ := configurationVolume R 2)
      ((crossPlan g h u v).sample_measurable (crossGrid P g h))
      (crossWeight_measurable hf) (crossWeight_bound hb)

theorem integral_placed_mul (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    (∫ σ, placed ν p P g h R f u σ * placed ν p P g h R f v σ ∂ν.val.toMeasure) =
      ∫ x, crossDensity ν p P g h u v f x ∂configurationVolume R 2 := by
  simp_rw [placed_mul]
  rw [integral_sample _ _ _ (Plan.sample_measurable _ _)
    (crossWeight_measurable hf) (crossWeight_bound hb)]
  simp only [indexedDensity_fin, crossDensity]

end StressTensor.Orbit
end
