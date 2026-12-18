module

public import StressTensor.Local.Embed
public import StressTensor.Local.Grid.Upper
public import StressTensor.Affine.Covariance

/-! Zero extension of the model commutes with the likelihood derivative.
The comparison is made before differentiation, on the actual common
spin measure. No equality of finite halo priors is needed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated

open MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Observation UniqueCFT.Observation.Mixture
open StressTensor.Local (embed embed_read embed_apply extension)

variable {D T : Finset Site} (ν : CriticalState) (s : ℕ)
  (u : Site → Point 2) (γ : Site → ℝ) (h : D ⊆ T)

theorem padded_signal (σ : SpinConfiguration) :
    embed h (rawSignal D (strength ν s) σ) = rawSignal T (Local.Grid.weight ν s D) σ := by
  ext i
  by_cases hi : i.val ∈ D <;>
    simp [embed_apply, extension, rawSignal, Local.Grid.weight, hi, strength]

theorem padded_direction (σ : SpinConfiguration) :
    embed h (rawDirection D (strength ν s) u γ σ) =
      rawDirection T (Local.Grid.weight ν s D) u γ σ := by
  ext i
  by_cases hi : i.val ∈ D <;>
    simp [embed_apply, extension, rawDirection, Local.Grid.weight, hi, strength]

theorem padded_perturb (t : ℝ) (y : Space T) :
    density (prior ν D) (signal D (strength ν s) + t • direction D (strength ν s) u γ)
      (readProjection (embed h) y) =
    density (prior ν T) (signal T (Local.Grid.weight ν s D) +
      t • direction T (Local.Grid.weight ν s D) u γ) y := by
  rw [density_perturb, density_perturb]
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
  dsimp only
  rw [← padded_signal ν s h σ, ← padded_direction ν s u γ h σ, ← map_smul, ← map_add]
  simp only [Gaussian.kernel, readProjection_inner_right, LinearIsometry.norm_map]

theorem padded_score (y : Space T) :
    score ν D (strength ν s) u γ (readProjection (embed h) y) =
      score ν T (Local.Grid.weight ν s D) u γ y := by
  have ht := score_derivative ν D (strength ν s) u γ (readProjection (embed h) y)
  simp_rw [padded_perturb ν s u γ h] at ht
  exact ht.unique (score_derivative ν T _ u γ y)

theorem padded_mean {S : Finset ↥D} {P : Finset ↥T}
    (hm : ∀ i : ↥D, i ∈ S ↔ (⟨i.val,h i.property⟩ : ↥T) ∈ P) :
    meanScore ν D (strength ν s) u γ S = meanScore ν T (Local.Grid.weight ν s D) u γ P := by
  funext σ
  let a := select S (rawSignal D (strength ν s) σ) 0
  let b := select P (rawSignal T (Local.Grid.weight ν s D) σ) 0
  have he : readProjection (embed h) b = a := by
    ext i
    rw [embed_read]
    simp only [a,b,select_apply,PiLp.zero_apply,hm,
      rawSignal, Local.Grid.weight, ite_eq_left i.property, strength]
  have hf : Measurable (fun y => score ν D (strength ν s) u γ (y+a)) :=
    (score_continuous _ _ _ _ _).measurable.comp (measurable_id.add measurable_const)
  have hg := integral_map (μ := stdGaussian (Space T))
    (readProjection (embed h)).continuous.measurable.aemeasurable hf.aestronglyMeasurable
  rw [(measurePreserving_readProjection (embed h)).map_eq] at hg
  refine hg.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_))
  change score ν D (strength ν s) u γ (readProjection (embed h) y + a) =
    score ν T (Local.Grid.weight ν s D) u γ (y+b)
  rw [← he, ← map_add, padded_score]

theorem padded_cell {κ : Type} [Fintype κ] [DecidableEq κ] (p : ↥D → κ) (q : ↥T → κ)
    (he : ∀ i : ↥D, p i = q ⟨i.val,h i.property⟩) (j : κ) :
    Affine.cell ν D (strength ν s) u γ p j =
      Affine.cell ν T (Local.Grid.weight ν s D) u γ q j := by
  have hm (P : Finset κ) :=
    padded_mean ν s u γ h (S := visible D p P) (P := visible T q P)
      (fun i => by simp [visible,he])
  funext σ
  simp only [Affine.cell, uncentered, hm]

end StressTensor.Affine.Rotated
end
