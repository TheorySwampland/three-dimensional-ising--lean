module

public import StressTensor.Affine.Translation.Bound
public import UniqueCFT.Observation.Collision.Window
public import UniqueCFT.Observation.Entropy.Sum
import Mathlib.Tactic.Linarith

/-! A probability reweighting with a small square moment passes through
two conditional independent replicas without changing the density norm. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Posterior

open MeasureTheory Filter UniqueCFT.Observation UniqueCFT.Observation.Mixture

variable {Y : Type*} [MeasurableSpace Y]

def Tilt (μ ρ : Measure Y) : Prop :=
  ∃ h : Y → ℝ, IsDensity ρ h ∧ L2Bound ρ h 2 ∧ μ = densityMeasure ρ h

variable {μ ρ : Measure Y} {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {p : Y → Ω → ℝ}

private theorem first_replica [IsProbabilityMeasure ρ]
    (mp : ∀ i, Measurable (fun y => p y i)) (hp : ∀ y i, 0 ≤ p y i)
    (h1 : ∀ y, ∑ i, p y i = 1) :
    MeasurePreserving Prod.fst (replicaLaw ρ p p) ρ := by
  refine ⟨measurable_fst, ?_⟩
  ext s hs
  have h (y : Y) : (∫⁻ z : Ω × Ω, ENNReal.ofReal (p y z.1 * p y z.2) ∂Measure.count) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun z : Ω × Ω => p y z.1 * p y z.2)
      Integrable.of_finite (.of_forall fun z => mul_nonneg (hp _ _) (hp _ _)), integral_count]
    simp only [Fintype.sum_prod_type, ← Finset.sum_mul_sum, h1, one_mul, ENNReal.ofReal_one]
  rw [Measure.map_apply measurable_fst hs, replicaLaw, densityMeasure,
    withDensity_apply _ (measurable_fst hs),
    show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set (Ω × Ω)) by ext z; simp,
    setLIntegral_prod _ (measurable_pairWeight p p mp mp).ennreal_ofReal.aemeasurable,
    Measure.restrict_univ]
  simp only [h, setLIntegral_one]

private theorem replica_density {h : Y → ℝ} (hh : IsDensity ρ h)
    (mp : ∀ i, Measurable (fun y => p y i)) (hp : ∀ y i, 0 ≤ p y i) :
    replicaLaw (densityMeasure ρ h) p p = densityMeasure (replicaLaw ρ p p) (h ∘ Prod.fst) := by
  have hf : AEMeasurable (fun z : Y × Ω × Ω => ENNReal.ofReal (h z.1))
      (ρ.prod Measure.count) := hh.integrable.aemeasurable.ennreal_ofReal.comp_fst
  have hg := (measurable_pairWeight p p mp mp).aemeasurable (μ := ρ.prod Measure.count)
  rw [replicaLaw, ← densityMeasure_prod hh hg, replicaLaw,
    densityMeasure, densityMeasure, densityMeasure]
  simp only [Function.comp_apply]
  rw [← withDensity_mul₀ hg.ennreal_ofReal hf]
  apply withDensity_congr_ae
  exact .of_forall fun z => by
    simp only [Pi.mul_apply]
    rw [mul_comm (h z.1), ENNReal.ofReal_mul (mul_nonneg (hp _ _) (hp _ _))]

theorem Tilt.replica [IsProbabilityMeasure ρ] (ht : Tilt μ ρ)
    (mp : ∀ i, Measurable (fun y => p y i)) (hp : ∀ y i, 0 ≤ p y i)
    (h1 : ∀ y, ∑ i, p y i = 1) :
    Tilt (replicaLaw μ p p) (replicaLaw ρ p p) := by
  obtain ⟨h, hh, h2, rfl⟩ := ht
  have hr : MeasurePreserving Prod.fst (replicaLaw ρ p p) ρ := first_replica mp hp h1
  refine ⟨h ∘ Prod.fst, ⟨hr.quasiMeasurePreserving.ae hh.positive,
    (hr.integrable_comp hh.integrable.aestronglyMeasurable).mpr hh.integrable, ?_⟩,
    h2.comp hr, replica_density hh mp hp⟩
  have he := hh.integral_eq_one
  have hm : AEStronglyMeasurable h ((replicaLaw ρ p p).map Prod.fst) := by
    rw [hr.map_eq]
    exact hh.integrable.aestronglyMeasurable
  rw [← hr.map_eq, integral_map hr.aemeasurable hm] at he
  exact he

end StressTensor.Affine.Posterior
end
