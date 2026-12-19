module

public import UniqueCFT.Conformal.Radial.Markov
public import UniqueCFT.Conformal.Radial.EvenMean

/-! Transport between the real sphere and the time-zero plane, first
in the coordinates of the radial chart. Both are actual closed subspaces
of the same magnetic probability space. -/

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

abbrev realPlane (μ : FieldLaw) := lpMeas ℝ ℝ globalGerm 2 μ.toMeasure

/-- A single change of samples acts on the real and complex ambient spaces. -/
def recordPull (𝕜 : Type) [RCLike 𝕜] {e : TemperedField ≃ᵐ TemperedField}
    (hp : MeasurePreserving e μ.toMeasure μ.toMeasure) :
    Lp 𝕜 2 μ.toMeasure ≃ₗᵢ[𝕜] Lp 𝕜 2 μ.toMeasure :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ 𝕜 e hp) (by
    intro x
    refine ⟨Lp.compMeasurePreserving e.symm (hp.symm _) x, Lp.ext ?_⟩
    refine (Lp.coeFn_compMeasurePreserving _ hp).trans
      ((hp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving x
        (hp.symm _))).trans ?_)
    exact Filter.Eventually.of_forall fun ω => congrArg x (e.symm_apply_apply ω))

theorem recordPull_ae {𝕜 : Type} [RCLike 𝕜] (x : Lp 𝕜 2 μ.toMeasure) :
    recordPull 𝕜 hm x =ᵐ[μ.toMeasure] x ∘ φ :=
  Lp.coeFn_compMeasurePreserving x hm

theorem recordPull_const {𝕜 : Type} [RCLike 𝕜] (c : 𝕜) :
    recordPull 𝕜 hm (Lp.const 2 μ.toMeasure c) = Lp.const 2 μ.toMeasure c := by
  apply Lp.ext
  have hc := Lp.coeFn_const 2 μ.toMeasure c
  exact (recordPull_ae hm _).trans ((hm.quasiMeasurePreserving.ae_eq_comp hc).trans hc.symm)

section Restriction

variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {P Q : Submodule 𝕜 E} (e : E ≃ₗᵢ[𝕜] E) (hPQ : ∀ x, e x ∈ Q ↔ x ∈ P)

def onRecords : P ≃ₗᵢ[𝕜] Q where
  toFun x := ⟨e x.val, (hPQ x.val).mpr x.property⟩
  invFun y := ⟨e.symm y.val, (hPQ _).mp (by rw [e.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv y := Subtype.ext (e.apply_symm_apply _)
  map_add' x y := Subtype.ext (map_add e x.val y.val)
  map_smul' c x := Subtype.ext (map_smul e c x.val)
  norm_map' x := e.norm_map x.val

theorem onRecords_val (x : P) : (onRecords e hPQ x).val = e x.val := rfl

theorem onRecords_project [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection] (x : E) :
    onRecords e hPQ (P.orthogonalProjectionOnto x) = Q.orthogonalProjectionOnto (e x) := by
  apply Subtype.ext
  rw [onRecords_val, Submodule.coe_orthogonalProjectionOnto_apply,
    Submodule.coe_orthogonalProjectionOnto_apply]
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ((hPQ _).mpr (P.starProjection_apply_mem x)) ?_).symm
  intro y hy
  obtain ⟨z, rfl⟩ := e.surjective y
  rw [← map_sub, e.inner_map_map, Submodule.starProjection_inner_eq_zero _ _ ((hPQ z).mp hy)]

end Restriction

include h he in
theorem chartPull_mem (x : Ambient μ) :
    Chart.pull hμ hm x ∈ realPlane μ ↔ x ∈ sphere μ := by
  rw [← Submodule.starProjection_eq_self_iff, ← Chart.projects hμ hm h he,
    (Chart.pull hμ hm).injective.eq_iff, Submodule.starProjection_eq_self_iff]

def chartReal : Space μ ≃ₗᵢ[ℝ] ↥(realPlane μ) :=
  onRecords (recordPull ℝ (Chart.preserving hμ hm)) (chartPull_mem hμ hm h he)

theorem chartReal_val (x : Space μ) :
    (chartReal hμ hm h he x).val = Chart.pull hμ hm x.val := rfl

theorem chartReal_symm_val (y : realPlane μ) :
    ((chartReal hμ hm h he).symm y).val = Chart.push hμ hm y.val := by
  apply (Chart.pull hμ hm).injective
  rw [Chart.pull_push, ← chartReal_val hμ hm h he, LinearIsometryEquiv.apply_symm_apply]

theorem chartReal_vacuum :
    (chartReal hμ hm h he (Radial.vacuum μ)).val = Lp.const 2 μ.toMeasure (1 : ℝ) :=
  recordPull_const (Chart.preserving hμ hm) (1 : ℝ)

theorem chartReal_project (x : Ambient μ) :
    chartReal hμ hm h he ((sphere μ).orthogonalProjectionOnto x) =
      (realPlane μ).orthogonalProjectionOnto (Chart.pull hμ hm x) :=
  Subtype.ext (Chart.projects hμ hm h he x)

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
