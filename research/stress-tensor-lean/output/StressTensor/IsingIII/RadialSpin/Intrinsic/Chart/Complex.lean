module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Chart.Motion
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Complex.Basic

/-! Complexification by the same measure-preserving change of samples.
The map preserves the vacuum and commutes with orthogonal projection. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open MeasureTheory UniqueCFT UniqueCFT.Radial UniqueCFT.Coupling
open UniqueCFT.GNS.Spectrum UniqueCFT.Entropy.Kosaki
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {φ : TemperedField ≃ᵐ TemperedField}
    (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hm : MeasurePreserving φ μ.toMeasure μ.toMeasure)
    (h : Kelvin.Reads μ Δ φ) (he : φ.symm = φ)
    (hs : IsScaleCovariant μ Δ)

theorem recordPull_part (L : ℂ →L[ℝ] ℝ) (x : Bulk μ) :
    L.compLp (recordPull ℂ hm x) = recordPull ℝ hm (L.compLp x) := by
  apply Lp.ext
  refine (L.coeFn_compLp' _).trans (Filter.EventuallyEq.trans ?_
    ((recordPull_ae hm _).trans (hm.quasiMeasurePreserving.ae_eq_comp
      (L.coeFn_compLp' x))).symm)
  exact (recordPull_ae hm x).mono fun _ hw => congrArg L hw

theorem recordPull_local {U V : Set (Point 2)}
    (hUV : ∀ {x}, x ∈ localSpace μ U → recordPull ℝ hm x ∈ localSpace μ V)
    {x : Bulk μ} (hx : x ∈ lpMeas ℂ ℂ (localField U) 2 μ.toMeasure) :
    recordPull ℂ hm x ∈ lpMeas ℂ ℂ (localField V) 2 μ.toMeasure := by
  have hcv (y : Ambient μ) : recordPull ℂ hm (complexVector y) = complexVector (recordPull ℝ hm y) :=
    complexVector_comp hm y
  rw [← complexVector_parts x, map_add, map_smul, hcv, hcv]
  exact Submodule.add_mem _ (complexVector_mem (hUV (realPart_mem hx)))
    (Submodule.smul_mem _ _ (complexVector_mem (hUV (imagPart_mem hx))))

include h he in
theorem kComplex_mem (x : Bulk μ) :
    recordPull ℂ (kSample_preserving hμ hm hs) x ∈ Wick.plane μ ↔ x ∈ complexSphere μ := by
  rw [mem_complexSphere_iff, ← kPull_mem hμ hm h he hs, ← kPull_mem hμ hm h he hs]
  simp only [Entropy.Kosaki.realPart, imagPart, ← recordPull_part]
  refine ⟨fun hx => ⟨realPart_mem hx, imagPart_mem hx⟩, ?_⟩
  rintro ⟨hr, hi⟩
  rw [← complexVector_parts (recordPull ℂ _ x)]
  exact Submodule.add_mem _ (complexVector_mem hr)
    (Submodule.smul_mem _ _ (complexVector_mem hi))

include h in
theorem kComplex_inside {x : Bulk μ} (hx : x ∈ lpMeas ℂ ℂ (localField (inside 1)) 2 μ.toMeasure) :
    recordPull ℂ (kSample_preserving hμ hm hs) x ∈
      lpMeas ℂ ℂ (localField positiveTime) 2 μ.toMeasure :=
  recordPull_local _ (kPull_inside hμ hm h hs) hx

include h in
theorem kComplex_outside {x : Bulk μ} (hx : x ∈ lpMeas ℂ ℂ (localField (outside 1)) 2 μ.toMeasure) :
    recordPull ℂ (kSample_preserving hμ hm hs) x ∈
      lpMeas ℂ ℂ (localField Wick.negativeTime) 2 μ.toMeasure :=
  recordPull_local _ (kPull_outside hμ hm h hs) hx

def kComplex : Sphere μ ≃ₗᵢ[ℂ] Entropy.Planar.Space globalGerm μ.toMeasure :=
  onRecords (recordPull ℂ (kSample_preserving hμ hm hs)) (kComplex_mem hμ hm h he hs)

theorem kComplex_val (x : Sphere μ) :
    (kComplex hμ hm h he hs x).val = recordPull ℂ (kSample_preserving hμ hm hs) x.val := rfl

theorem kComplex_ae (x : Sphere μ) :
    (kComplex hμ hm h he hs x).val =ᵐ[μ.toMeasure] x.val ∘ kSample Δ φ :=
  recordPull_ae (kSample_preserving hμ hm hs) x.val

theorem kComplex_embed (x : Space μ) :
    (kComplex hμ hm h he hs (embed x)).val = complexVector (kReal hμ hm h he hs x).val :=
  complexVector_comp (kSample_preserving hμ hm hs) x.val

theorem kComplex_vacuum :
    kComplex hμ hm h he hs (embed (Radial.vacuum μ)) = Entropy.Planar.vacuum globalGerm μ.toMeasure := by
  apply Subtype.ext
  rw [kComplex_embed, kReal_vacuum]
  apply Lp.ext
  refine (Complex.ofRealCLM.coeFn_compLp' _).trans (Filter.EventuallyEq.trans ?_
    (Entropy.Planar.vacuum_ae _ _).symm)
  filter_upwards [Lp.coeFn_const 2 μ.toMeasure (1 : ℝ)] with ω hw
  exact (congrArg Complex.ofRealCLM hw).trans Complex.ofReal_one

theorem kComplex_project (x : Bulk μ) :
    kComplex hμ hm h he hs ((complexSphere μ).orthogonalProjectionOnto x) =
      (Wick.plane μ).orthogonalProjectionOnto (recordPull ℂ (kSample_preserving hμ hm hs) x) :=
  onRecords_project _ (kComplex_mem hμ hm h he hs) x

theorem kComplex_project_embed (x : Ambient μ) :
    kComplex hμ hm h he hs (embed ((sphere μ).orthogonalProjectionOnto x)) =
      (Wick.plane μ).orthogonalProjectionOnto
        (complexVector (recordPull ℝ (kSample_preserving hμ hm hs) x)) := by
  apply Subtype.ext
  rw [kComplex_embed, kReal_project, Submodule.coe_orthogonalProjectionOnto_apply,
    Submodule.coe_orthogonalProjectionOnto_apply]
  exact (complexVector_project _).symm

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
