module

public import StressTensor.Mirror.Noise.Leg
public import StressTensor.Affine.Readout

/-! Transport the common noise before averaging. The constant detector
is invariant under relabelling and changes sign under reversal. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open Filter MeasureTheory ProbabilityTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal shiftReading)
open UniqueCFT.Report.Spatial (Cube)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate)
open StressTensor.Affine
open scoped RealInnerProductSpace

variable {D E : Finset Site} {s : ℕ} {x y : Site} {A B : Tensor} {σ τ : SpinConfiguration}

theorem noiseLeg_transport (ν : CriticalState) (D : Finset Site) (s : ℕ) (x : Site)
    (A : Tensor) (w : Site → ℝ) (σ : SpinConfiguration) (U : Space E ≃ₗᵢ[ℝ] Space D) :
    noiseLeg ν D s x A w σ =
      ∫ u, noisy ν D s x A σ (transport U u) *
        ⟪detector D (strength ν s) w, U u.1⟫ ∂noise E := by
  have hp := transport_preserving U
  have hm : Measurable (fun u : Noise D => noisy ν D s x A σ u *
      ⟪detector D (strength ν s) w, u.1⟫) :=
    (fluctuation_measurable _ _ _ _ _ _ _ _).mul (measurable_const.inner measurable_fst)
  rw [noiseLeg, ← hp.map_eq, integral_map hp.aemeasurable hm.aestronglyMeasurable]
  rfl

theorem noiseLeg_reindex (ν : CriticalState) (e : ↥D ≃ ↥E) (c : ℝ)
    (he : ∀ u : Noise E, noisy ν D s x A σ (transport (reindex e) u) =
      noisy ν E s y B τ u) :
    noiseLeg ν D s x A (fun _ => c) σ = noiseLeg ν E s y B (fun _ => c) τ := by
  have hd : detector D (strength ν s) (fun _ => c) =
      reindex e (detector E (strength ν s) (fun _ => c)) := by ext; rfl
  rw [noiseLeg_transport ν D s x A _ σ (reindex e), noiseLeg]
  exact integral_congr_ae (Eventually.of_forall fun u => by
    dsimp only
    rw [hd, he u, LinearIsometryEquiv.inner_map_map])

theorem noiseLeg_shift (ν : CriticalState) (s : ℕ) (M : ℝ) (x : Site)
    (A : Tensor) (c : ℝ) :
    noiseLeg ν (translate x (domain s M)) s x A (fun _ => c) =
      shiftReading x (constantLeg ν s M A c) := by
  funext σ
  let D := domain s M
  symm
  unfold shiftReading constantLeg
  refine noiseLeg_reindex ν (shiftIndex D x) c fun u => ?_
  have hu : (fun i => velocity A 0 (i-x)) = velocity A x := by
    funext i
    simp only [velocity, sub_zero]
  have he := fluctuation_covariant (shift_covariance ν (strength ν s) (velocity A 0) 0 D x)
    (label D s 0) (label (translate x D) s x) (shiftLabel D s x)
    (visible_shift D s x) (origin D s 0) σ u
  rw [hu] at he
  exact he

theorem constantLeg_cube (ν : CriticalState) (hs : Odd s) (M : ℝ) (A : Tensor)
    (c : ℝ) (g : Cube) (σ : SpinConfiguration) :
    constantLeg ν s M A c (σ ∘ g.site) = constantLeg ν s M (rotate g A) c σ := by
  unfold constantLeg
  refine noiseLeg_reindex ν (siteEquiv g s M) c fun u => ?_
  have he := fluctuation_covariant (cube_covariance g A ν s M)
    (label (domain s M) s 0) (label (domain s M) s 0)
    (gridEquiv g hs M) (visible_cube g M hs) (origin (domain s M) s 0) σ u
  have ho : gridEquiv g hs M (origin (domain s M) s 0) = origin (domain s M) s 0 :=
    Subtype.ext (Contact.site_zero g)
  rw [ho] at he
  exact he

theorem noiseLeg_flip (ν : CriticalState) (D : Finset Site) (s : ℕ) (x : Site)
    (A : Tensor) (w : Site → ℝ) (σ : SpinConfiguration) :
    noiseLeg ν D s x A w (fun i => !(σ i)) = -noiseLeg ν D s x A w σ := by
  let U : Space D ≃ₗᵢ[ℝ] Space D := LinearIsometryEquiv.neg ℝ
  rw [noiseLeg_transport ν D s x A w _ U, noiseLeg, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have he := fluctuation_covariant (reversal_covariance ν (strength ν s) (velocity A x) 0 D)
    (label D s x) (label D s x) (Equiv.refl _) (fun T y => by
      simpa using select_neg (visible D (label D s x) T) y) (origin D s x) σ u
  change noisy ν D s x A (fun i => !(σ i)) (transport U u) = noisy ν D s x A σ u at he
  dsimp only
  rw [he, show U u.1 = -u.1 from rfl, inner_neg_right, mul_neg]

end StressTensor.Ward
end
