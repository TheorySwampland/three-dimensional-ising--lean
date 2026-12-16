module

public import UniqueCFT.Lattice.Transfer.Extension

/-!
# Strong convergence of lattice record projections to a magnetic germ

The remaining hypotheses are all about the limiting bulk realization.
Both comparisons of finite spin records use the critical state itself.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Narrow.Germ

open MeasureTheory Filter Bornology Entropy Entropy.Kosaki Transfer
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {U Γ : Set ℂ} {S : ℕ → Finset Site}
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℕ → Ω → SpinConfiguration}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : E →ₗᵢ[ℝ] Lp ℝ 2 P}
    {B : Submodule ℝ E}

theorem Tracks.recovery (h : Tracks a U Γ S) (ha : IsVanishingMesh a)
    (hσ : ∀ n, MeasurePreserving (σ n) P ν.val.toMeasure)
    (hU : IsBounded U) (hc : IsClosed U)
    (hΓ : CurveCover Γ) (hi : frontier U ⊆ Γ) (ho : Γ ⊆ U)
    (hs : ∀ d : ℝ, 0 < d → ∀ b ∈ B, BulkApprox a σ (upper U d) (J b) ∧
      BulkApprox a σ lower (J b))
    (hd : Dense (remote a σ U J)) :
    GermRecovery J B (fun n => spinSpace (hσ n) (S n)) :=
  recovery_of_windows ha ha hσ hU hΓ ho (h.extension hU hc hi ha ha)
    (fun k => half_pos (ha.1 k))
    (fun k => Eventually.of_forall fun n => planeRecord_covered hU (ha.1 n) (a k))
    (fun k => hs _ (half_pos (ha.1 k))) hd

theorem Tracks.germ_limit [TopologicalSpace.SeparableSpace E] [CompleteSpace E]
    [B.HasOrthogonalProjection] (h : Tracks a U Γ S)
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hK : RepresentsSeparatedMoments μ K)
    (hσ : ∀ n, MeasurePreserving (σ n) P ν.val.toMeasure)
    (hU : IsBounded U) (hc : IsClosed U)
    (hΓ : CurveCover Γ) (hi : frontier U ⊆ Γ) (ho : Γ ⊆ U)
    (hs : ∀ d : ℝ, 0 < d → ∀ b ∈ B, BulkApprox a σ (upper U d) (J b) ∧
      BulkApprox a σ lower (J b))
    {N : ℕ → Submodule ℝ E} [∀ k, (N k).HasOrthogonalProjection]
    (hN : (⨅ k, N k) ≤ B)
    (hw : ∀ k, ∃ (d : ℝ) (m : MeasurableSpace Ω), 0 < d ∧ m ≤ mΩ ∧
      TileWindows ν p a σ P m (Metric.thickening d (lift '' U)) ∧
      ∀ W : Ω → ℝ, Measurable[m] W → (∀ ω, |W ω| ≤ 1) →
        ∃ b ∈ N k, ‖b‖ ≤ 1 ∧ J b =ᵐ[P] W)
    (hd : Dense (remote a σ U J)) :
    GermLimit J B (fun n => spinSpace (hσ n) (S n)) :=
  GermLimit.of_bounds hd (h.recovery hμ.1 hσ hU hc hΓ hi ho hs hd)
    (locality_of_windows hμ hK hσ hU h.plane h.inside hN hw hd)

end UniqueCFT.Narrow.Germ
end
