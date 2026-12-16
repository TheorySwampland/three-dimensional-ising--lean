module

public import UniqueCFT.Lattice.Strip.Window.GermRecord

/-! Inclusion of finite observations descends to the limiting germ
projections. This automatically puts all retained single-copy germs
inside the time-zero space used for the realization. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter Submodule
open scoped Topology

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {J : E →ₗᵢ[ℝ] H} {P Q : Submodule ℝ E}
    [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]
    {U V : ℕ → Submodule ℝ H}
    [∀ n, (U n).HasOrthogonalProjection] [∀ n, (V n).HasOrthogonalProjection]

theorem GermLimit.le_of_eventual (h : GermLimit J Q V) (g : GermLimit J P U)
    (hle : ∀ᶠ n in atTop, V n ≤ U n) : Q ≤ P := by
  intro x hx
  have ht := h.recovery x hx
  have hp := g (x := x) ht
  apply starProjection_eq_self_iff.mp
  apply J.injective
  refine tendsto_nhds_unique_of_eventuallyEq hp ht ?_
  filter_upwards [hle] with n hn
  exact starProjection_eq_self_iff.mpr (hn ((V n).orthogonalProjectionOnto (J x)).property)

end UniqueCFT.Entropy.Kosaki

namespace UniqueCFT.StripWindow.Germ

open Entropy Entropy.Kosaki QFTModel.Ising3D MeasureTheory Filter

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ρ : Measure Ξ} [IsProbabilityMeasure μ]
    {ν : CriticalState} {σ : ℕ → Ω → SpinConfiguration} {X : Ω → Ξ}
    {hσ : ∀ n, MeasurePreserving (σ n) μ ν.val.toMeasure}
    {hX : MeasurePreserving X μ ρ} {U V : ℕ → Finset PlaneSite}
    {P Q : Submodule ℝ (Lp ℝ 2 ρ)} [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]

theorem read_mono {n : ℕ} (hn : V n ⊆ U n) :
    recordSpace μ (measurable_read hσ V n) ≤ recordSpace μ (measurable_read hσ U n) := by
  rintro _ ⟨g, rfl⟩
  let f := fun u : Pattern (U n) => g (fun i => u ⟨i.val, hn i.property⟩)
  refine ⟨f, Lp.ext ?_⟩
  exact (recordMap_ae μ (measurable_read hσ U n) f).trans
    (recordMap_ae μ (measurable_read hσ V n) g).symm

theorem Limit.le (h : Limit hσ hX Q V) (g : Limit hσ hX P U)
    (hle : ∀ᶠ n in atTop, V n ⊆ U n) : Q ≤ P :=
  GermLimit.le_of_eventual h g (hle.mono fun _ hn => read_mono (hσ := hσ) hn)

end UniqueCFT.StripWindow.Germ
end
