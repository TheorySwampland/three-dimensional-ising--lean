module

public import UniqueCFT.Lattice.Strip.Window.GermRecovery
public import UniqueCFT.Lattice.Strip.Window.GermRealization

/-! The full volume needs only strong recovery of plane vectors. The
upper bound on the moving prediction is unnecessary to construct
the two-copy chart or to realize its constant vacuum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter MeasureTheory Submodule
open scoped Topology

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ρ : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    {P : Submodule ℝ (Lp ℝ 2 ρ)} {X : Ω → Ξ}
    {U : ℕ → Submodule ℝ (Lp ℝ 2 μ)} [∀ n, (U n).HasOrthogonalProjection]

omit [IsProbabilityMeasure ρ] in
theorem GermRecovery.square (hX : MeasurePreserving X μ ρ)
    (h : GermRecovery (Lp.compMeasurePreservingₗᵢ ℝ _ hX) P U) :
    GermRecovery (Lp.compMeasurePreservingₗᵢ ℝ _ (hX.prod hX)) (productSpace P P)
      (fun n => productSpace (U n) (U n)) := by
  let J := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ _ (hX.prod hX)
  let V := fun n => productSpace (U n) (U n)
  suffices productSpace P P ≤ recoverable J V from fun _ hx => this hx
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) (recoverable_closed J V)
  rintro _ ⟨x,hx,y,hy,rfl⟩
  change Tendsto (fun n => (productSpace (U n) (U n)).starProjection
    (J (productVector x y))) atTop (𝓝 (J (productVector x y)))
  have he : J (productVector x y) =
      productVector (Lp.compMeasurePreservingₗᵢ ℝ X hX x) (Lp.compMeasurePreservingₗᵢ ℝ X hX y) :=
    productVector_comp hX hX x y
  rw [he]
  simp only [productSpace_project]
  exact productVector_tendsto (h x hx) (h y hy)

end UniqueCFT.Entropy.Kosaki

namespace UniqueCFT.StripWindow.Germ

open Entropy Entropy.Kosaki Filter MeasureTheory QFTModel.Ising3D
open scoped Topology

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ρ : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    {ν : CriticalState} {σ : ℕ → Ω → SpinConfiguration} {X : Ω → Ξ}
    {hσ : ∀ n, MeasurePreserving (σ n) μ ν.val.toMeasure}
    {hX : MeasurePreserving X μ ρ} {U : ℕ → Finset PlaneSite}
    {P : Submodule ℝ (Lp ℝ 2 ρ)}

/-- One-sided data for the full finite volume. -/
def Recovery (hσ : ∀ n, MeasurePreserving (σ n) μ ν.val.toMeasure)
    (hX : MeasurePreserving X μ ρ) (P : Submodule ℝ (Lp ℝ 2 ρ))
    (U : ℕ → Finset PlaneSite) : Prop :=
  GermRecovery (Lp.compMeasurePreservingₗᵢ ℝ X hX) P
    (fun n => recordSpace μ (measurable_read hσ U n))

omit [IsProbabilityMeasure ρ] in
theorem Recovery.reads (h : Recovery hσ hX P U) :
    Reads (UniqueCFT.Transfer.Copies.product hσ) U (embed hX P) := by
  intro a
  let hz := fun n => ((measurable_read hσ U n).comp measurable_fst).prodMk
    ((measurable_read hσ U n).comp measurable_snd)
  let M := fun n => recordSpace (μ.prod μ) (hz n)
  let v := embed hX P a
  have he (n : ℕ) : M n = productSpace (recordSpace μ (measurable_read hσ U n))
      (recordSpace μ (measurable_read hσ U n)) := recordSpace_prod μ μ _ _
  have ht : Tendsto (fun n => (M n).starProjection v) atTop (𝓝 v) := by
    have hsq := GermRecovery.square hX h
    have hx := hsq a.val a.property
    simpa only [he] using! hx
  choose g hg using fun n => recordSpace_read (hz n) ((M n).starProjection v)
    (((M n).orthogonalProjectionOnto v).property)
  refine ⟨fun n i j => g n (i,j), ht.congr fun n => ?_⟩
  apply Lp.ext
  exact (hg n).trans ((draw (UniqueCFT.Transfer.Copies.product hσ) n (U n)).lift_ae
    (fun i j => g n (i,j))).symm

/-- At a full volume use a constant plane vector and strong recovery.
Retained regions still use full projection convergence. -/
def ofRecovery {P₀ : ℕ → Pair} (b : ∀ n, Buffer (P₀ n))
    (h : Recovery hσ hX P (fun n => (b n).volume))
    (w : P) (hw : w.val =ᵐ[ρ] fun _ => (1 : ℝ)) :
    Realization P₀ ν (μ.prod μ) (Space P) where
  buffer := b
  copies := UniqueCFT.Transfer.Copies.product hσ
  embed := embed hX P
  vacuum := ⟨productVector w.val w.val, productVector_mem w.property w.property⟩
  unit := by
    have hu := (hX.prod hX).quasiMeasurePreserving.ae_eq_comp (productVector_ae_of hw hw)
    exact (Lp.coeFn_compMeasurePreserving _ (hX.prod hX)).trans
      (hu.trans (Eventually.of_forall fun _ => one_mul _))
  recover := h.reads

end UniqueCFT.StripWindow.Germ
end
