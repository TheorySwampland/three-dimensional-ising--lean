module

public import UniqueCFT.Lattice.Strip.Window.GermRecord

/-! The two-copy strip-window realization on the actual tensor product
of the time-zero germ. The vacuum and all recovery vectors are derived
from the single-copy convergence of the full observation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Germ

open Entropy Entropy.Kosaki QFTModel.Ising3D MeasureTheory Filter
open scoped Topology

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ρ : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    {ν : CriticalState} {σ : ℕ → Ω → SpinConfiguration} {X : Ω → Ξ}
    {hσ : ∀ n, MeasurePreserving (σ n) μ ν.val.toMeasure}
    {hX : MeasurePreserving X μ ρ} {U : ℕ → Finset PlaneSite}
    {P : Submodule ℝ (Lp ℝ 2 ρ)} [P.HasOrthogonalProjection]

abbrev Space (P : Submodule ℝ (Lp ℝ 2 ρ)) := ↥(productSpace P P)

def embed (hX : MeasurePreserving X μ ρ) (P : Submodule ℝ (Lp ℝ 2 ρ)) :
    Space P →ₗᵢ[ℝ] Lp ℝ 2 (μ.prod μ) :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ (hX.prod hX)).comp (productSpace P P).subtypeₗᵢ

theorem Limit.vacuum (h : Limit hσ hX P U) :
    ∃ a : Space P, embed hX P a =ᵐ[μ.prod μ] fun _ => (1 : ℝ) := by
  obtain ⟨a, ha, he⟩ := GermLimit.constant (hX.prod hX)
    (fun n => ((measurable_read hσ U n).comp measurable_fst).prodMk
      ((measurable_read hσ U n).comp measurable_snd)) (h.prod h) 1
  exact ⟨⟨a, ha⟩, he⟩

theorem Limit.reads (h : Limit hσ hX P U) :
    Reads (UniqueCFT.Transfer.Copies.product hσ) U (embed hX P) := by
  intro a
  let hz := fun n => ((measurable_read hσ U n).comp measurable_fst).prodMk
    ((measurable_read hσ U n).comp measurable_snd)
  let M := fun n => recordSpace (μ.prod μ) (hz n)
  let v := embed hX P a
  have ht : Tendsto (fun n => (M n).starProjection v) atTop (𝓝 v) :=
    GermLimit.recovery (h.prod h) a.val a.property
  choose g hg using fun n => recordSpace_read (hz n) ((M n).starProjection v)
    (((M n).orthogonalProjectionOnto v).property)
  refine ⟨fun n i j => g n (i,j), ht.congr fun n => ?_⟩
  apply Lp.ext
  exact (hg n).trans ((draw (UniqueCFT.Transfer.Copies.product hσ) n (U n)).lift_ae
    (fun i j => g n (i,j))).symm

variable {P₀ : ℕ → Pair}

/-- The finite charts use the original sampled spins on two
independent copies of the given probability space. -/
def realization (b : ∀ n, Buffer (P₀ n))
    (h : Limit hσ hX P (fun n => (b n).volume)) :
    Realization P₀ ν (μ.prod μ) (Space P) where
  buffer := b
  copies := UniqueCFT.Transfer.Copies.product hσ
  embed := embed hX P
  vacuum := h.vacuum.choose
  unit := h.vacuum.choose_spec
  recover := h.reads

end UniqueCFT.StripWindow.Germ
end
