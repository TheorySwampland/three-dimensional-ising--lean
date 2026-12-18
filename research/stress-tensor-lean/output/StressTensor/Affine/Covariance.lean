module

public import StressTensor.Affine.Cell
import UniqueCFT.Observation.MaskMixture

/-! Transformation of the critical finite scores. We change variables
in the actual spin expectation before differentiating. In particular,
the auxiliary one-step halos may be different on the two sides. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Observation (averageIncrement_relabel cellIncrement)
open UniqueCFT.Observation.Mixture (density)
open UniqueCFT.Observation.Gaussian (kernel)

/-- Intertwining the finite observations, including the perturbation,
with a symmetry of the actual state. -/
structure Covariance (ν : CriticalState) (D D' : Finset Site) (b b' : Site → ℝ)
    (u v : Site → Point 2) (γ δ : Site → ℝ) (g : SpinConfiguration → SpinConfiguration)
    (U : Space D' ≃ₗᵢ[ℝ] Space D) : Prop where
  spin : ∀ {S : Finset Site} {F : SpinConfiguration → ℝ}, SpinLocal S F →
    (∫ σ, F (g σ) ∂ν.val.toMeasure) = ∫ σ, F σ ∂ν.val.toMeasure
  sig : ∀ σ, rawSignal D b (g σ) = U (rawSignal D' b' σ)
  dir : ∀ σ, rawDirection D b u γ (g σ) = U (rawDirection D' b' v δ σ)

variable (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)
    (u : Site → Point 2) (γ : Site → ℝ)

/-- The likelihood at any real parameter, using the unmodified prior. -/
theorem density_perturb (t : ℝ) (y : Space D) :
    density (prior ν D) (signal D b + t • direction D b u γ) y =
      ∫ σ, kernel (rawSignal D b σ + t • rawDirection D b u γ σ) y ∂ν.val.toMeasure :=
  (integral_signal_direction ν D b u γ (fun s v => kernel (s + t • v) y)).symm

theorem kernel_local (t : ℝ) (y : Space D) :
    SpinLocal (stencil D)
      (fun σ => kernel (rawSignal D b σ + t • rawDirection D b u γ σ) y) := by
  intro σ τ h
  simp only [direction_reads D b u γ σ τ h,
    signal_reads D b σ τ (fun i hi => h i (mem_stencil D hi))]

namespace Covariance

variable {ν D b u γ} {D' : Finset Site} {b' δ : Site → ℝ} {v : Site → Point 2}
    {g : SpinConfiguration → SpinConfiguration} {U : Space D' ≃ₗᵢ[ℝ] Space D}
    (h : Covariance ν D D' b b' u v γ δ g U)

include h

theorem likelihood (t : ℝ) (y : Space D') :
    density (prior ν D) (signal D b + t • direction D b u γ) (U y) =
      density (prior ν D') (signal D' b' + t • direction D' b' v δ) y := by
  rw [density_perturb, density_perturb, ← h.spin (kernel_local D b u γ t (U y))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
  simp only [h.sig, h.dir, ← map_smul, ← map_add]
  exact UniqueCFT.Observation.Gaussian.kernel_isometry U.toLinearIsometry _ _

theorem at_report (y : Space D') :
    score ν D b u γ (U y) = score ν D' b' v δ y := by
  have ht := score_derivative ν D b u γ (U y)
  simp_rw [h.likelihood] at ht
  exact ht.unique (score_derivative ν D' b' v δ y)

/-- The mask acts on the data, not on the model in the likelihood. -/
theorem mean {S : Finset ↥D} {S' : Finset ↥D'}
    (hmask : ∀ x, select S (U x) 0 = U (select S' x 0)) (σ : SpinConfiguration) :
    meanScore ν D b u γ S (g σ) = meanScore ν D' b' v δ S' σ := by
  unfold meanScore
  rw [h.sig, hmask]
  have hm : Measurable (fun y => score ν D b u γ (y + U (select S' (rawSignal D' b' σ) 0))) :=
    (score_continuous ν D b u γ).measurable.comp (measurable_id.add measurable_const)
  have he := integral_map (μ := stdGaussian (Space D')) U.continuous.measurable.aemeasurable
    hm.aestronglyMeasurable
  rw [stdGaussian_map] at he
  rw [he]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => by simp only [← map_add, h.at_report])

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
    (p : ↥D → ι) (q : ↥D' → κ) (e : ι ≃ κ)
    (hm : ∀ A x, select (visible D p A) (U x) 0 =
      U (select (visible D' q (A.map e.toEmbedding)) x 0))

include hm

theorem contrast (i : ι) (σ : SpinConfiguration) :
    uncentered ν D b u γ p i (g σ) = uncentered ν D' b' v δ q (e i) σ := by
  let F (A : Finset ι) := meanScore ν D b u γ (visible D p A) (g σ)
  let G (A : Finset κ) := meanScore ν D' b' v δ (visible D' q A) σ
  have he : UniqueCFT.Observation.averageIncrement F i =
      UniqueCFT.Observation.averageIncrement G (e i) := by
    refine averageIncrement_relabel e F G i fun A _ => ?_
    have hs : (insert i A).map e.toEmbedding = insert (e i) (A.map e.toEmbedding) := by
      rw [Finset.map_insert, Equiv.coe_toEmbedding]
    dsimp only [F, G, cellIncrement]
    rw [h.mean (hm (insert i A)), h.mean (hm A), hs]
  simpa only [uncentered, UniqueCFT.Observation.averageIncrement_apply,
    UniqueCFT.Observation.averageIncrement, F, G, cellIncrement, Pi.sub_apply,
    Finset.expect_apply] using he

theorem centered (i : ι) (σ : SpinConfiguration) :
    cell ν D b u γ p i (g σ) = cell ν D' b' v δ q (e i) σ := by
  unfold cell
  rw [← h.spin (uncentered_local ν D b u γ p i)]
  simp only [h.contrast p q e hm]

end Covariance
end StressTensor.Affine
end
