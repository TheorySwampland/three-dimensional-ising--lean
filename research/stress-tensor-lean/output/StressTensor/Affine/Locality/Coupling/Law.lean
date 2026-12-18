module

public import StressTensor.Affine.Locality.Coupling.Joint
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
Realize the true interior density against the common exterior report by
three independent Gaussian noises and a single critical spin pattern.
The unused exterior noise is explicitly transported through the change
of measure. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality.Coupling

open MeasureTheory ProbabilityTheory QFTModel.Ising3D
open UniqueCFT.Observation UniqueCFT.Observation.Mixture

section Permute

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure X) (Γ : Measure Y) [SFinite ρ] [SFinite Γ]

def exchange (z : (X × Y) × Y) : (X × Y) × Y := ((z.1.1,z.2),z.1.2)

theorem exchange_preserving :
    MeasurePreserving exchange ((ρ.prod Γ).prod Γ) ((ρ.prod Γ).prod Γ) := by
  have h := measurePreserving_prodAssoc ρ Γ Γ
  have hs : MeasurePreserving Prod.swap (Γ.prod Γ) (Γ.prod Γ) := Measure.measurePreserving_swap
  exact (MeasurePreserving.symm _ h).comp (((MeasurePreserving.id ρ).prod hs).comp h)

theorem exchange_density {F : X × Y → ℝ} (hF : Measurable F) :
    MeasurePreserving exchange ((densityMeasure (ρ.prod Γ) F).prod Γ)
      (densityMeasure ((ρ.prod Γ).prod Γ) (fun z => F (z.1.1,z.2))) := by
  have he : (densityMeasure (ρ.prod Γ) F).prod Γ =
      densityMeasure ((ρ.prod Γ).prod Γ) (fun z => F z.1) :=
    prod_withDensity_left hF.ennreal_ofReal
  rw [he]
  exact measurePreserving_densityMeasure (exchange_preserving ρ Γ)
    (hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).aemeasurable
    (Filter.Eventually.of_forall fun _ => rfl)

end Permute

variable {D : Finset Site} (ν : CriticalState) (a : Site → ℝ) (B : Finset ↥D)

def padded (σ : State D) : Local.Joint D :=
  WithLp.toLp 2 (outerSignal B a σ,Norm.innerSignal D a B σ)

def pairReport (z : Sample D) : Space D × Space D :=
  (outerSignal B a z.1 + z.2.1, Norm.innerSignal D a B z.1 + z.2.2)

def pairDensity := conditionalDensity (Norm.outerPrior ν D a B) (Norm.innerSignal D a B)

def pairLaw := densityMeasure ((Local.reportLaw (prior ν D) (outerSignal B a)).prod
  (stdGaussian (Space D))) (pairDensity ν a B)

theorem pair_measurable : Measurable (pairDensity ν a B) :=
  measurable_conditionalDensity _ _ (measurable_posterior (prior ν D) (outerSignal B a))

theorem pair_preserving : MeasurePreserving (pairReport a B) (law ν D) (pairLaw ν a B) := by
  let := finiteLaw_probability (prior_nonneg ν D) (prior_total ν D)
  have h : MeasurePreserving (MeasurableEquiv.toLp 2 (Space D × Space D)).symm
      (stdGaussian (Local.Joint D)) (Ward.noise D) :=
    Gaussian.measurePreserving_split (B := Space D) (F := Space D) (Local.fullSplit D)
  have h₁ := (measurePreserving_report (prior ν D) (padded a B) (prior_nonneg ν D)).comp
    ((MeasurePreserving.id (finiteLaw (prior ν D))).prod (MeasurePreserving.symm _ h))
  have h₂ := Mixture.measurePreserving_split (Local.fullSplit D) (prior ν D)
    (padded a B) (prior_nonneg ν D) (prior_total ν D)
  exact h₂.comp h₁

theorem joint_preserving :
    MeasurePreserving (fun z : State D × Triple D => joint a B z.1 z.2)
      ((finiteLaw (prior ν D)).prod (noise D)) (experiment ν a B) := by
  let P := finiteLaw (prior ν D)
  let G := stdGaussian (Space D)
  let ρ := Local.reportLaw (prior ν D) (outerSignal B a)
  let : IsProbabilityMeasure P := finiteLaw_probability (prior_nonneg ν D) (prior_total ν D)
  let : IsProbabilityMeasure ρ :=
    Local.probability_report _ _ (prior_nonneg ν D) (prior_total ν D)
  have h₁ := (MeasurePreserving.id P).prod (exchange_preserving G G)
  have h₂ := MeasurePreserving.symm _ (measurePreserving_prodAssoc P (G.prod G) G)
  have h₃ := (pair_preserving ν a B).prod (MeasurePreserving.id G)
  have h₄ := exchange_density ρ G (pair_measurable ν a B)
  rw [experiment,outer,outer_univ]
  exact h₄.comp (h₃.comp (h₂.comp h₁))

theorem pull {K : ℝ} {H : Triple D → ℝ} (h : L2Bound (experiment ν a B) H K) :
    L2Bound ((finiteLaw (prior ν D)).prod (noise D)) (fun z => H (joint a B z.1 z.2)) K :=
  h.comp (joint_preserving ν a B)

end StressTensor.Affine.Locality.Coupling
