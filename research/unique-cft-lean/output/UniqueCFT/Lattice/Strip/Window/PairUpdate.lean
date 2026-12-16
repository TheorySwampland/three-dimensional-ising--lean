module

public import UniqueCFT.Lattice.Strip.Window.PatchLimit
public import UniqueCFT.Lattice.Strip.Window.GermRetained
public import UniqueCFT.Lattice.Strip.Window.GermMultiplier
public import UniqueCFT.Lattice.Strip.Window.JointPullback

/-! The genuine exterior resampling operator on the time-zero Hilbert
space. Both multiplication operators and the compressed joint
prediction are obtained from the single-copy germ inputs. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D Likelihood

namespace Germ

set_option synthInstance.maxSize 512

variable {Ω Ξ : Type*} [MeasurableSpace Ω] {m : MeasurableSpace Ξ} [m₀ : MeasurableSpace Ξ]
    {μ : Measure Ω} {ρ : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    [Fact (m ≤ m₀)] {ν : CriticalState} {σ : ℕ → Ω → SpinConfiguration} {X : Ω → Ξ}
    (hσ : ∀ n, MeasurePreserving (σ n) μ ν.val.toMeasure) (hX : MeasurePreserving X μ ρ)
    {Q R : Submodule ℝ (Lp ℝ 2 ρ)} [Q.HasOrthogonalProjection] [R.HasOrthogonalProjection]
    {P₀ : ℕ → Pair} (b : ∀ n, Buffer (P₀ n))
    (h : Limit hσ hX (lpMeas ℝ ℝ m 2 ρ) (fun n => (b n).volume))
    (s : ∀ n, Patch ((b n).volume \ (P₀ n).first))
    (t : ∀ n, Patch ((b n).volume \ (P₀ n).second))

theorem field_resample
    (hs : Limit hσ hX Q (fun n => (b n).volume \ (s n).sites))
    (ht : Limit hσ hX R (fun n => (b n).volume \ (t n).sites))
    (q : FieldRatio (planeLaw ν) μ m X (fun n => planeRead ∘ σ n)
      (fun n => (s n).sites) (fun n => (s n).ring) (fun n => (s n).outer))
    (q' : FieldRatio (planeLaw ν) μ m X (fun n => planeRead ∘ σ n)
      (fun n => (t n).sites) (fun n => (t n).ring) (fun n => (t n).outer)) :
    let P := lpMeas ℝ ℝ m 2 ρ
    let L := realization (hσ := hσ) (hX := hX) (P := P) b h
    ∃ M : Space P →L[ℝ] Space P,
      (∀ a, L.embed (M a) =ᵐ[μ.prod μ] fun z => (q.root (X z.1) * q'.root (X z.2)) *
        L.embed a z) ∧
      L.Approximates (fun n => (b n).resample (s n) (t n) ν)
        (M.comp ((retained P Q R).starProjection.comp M)) := by
  let P := lpMeas ℝ ℝ m 2 ρ
  let L := realization (hσ := hσ) (hX := hX) (P := P) b h
  obtain ⟨M, hM⟩ := multiplier hX (Fact.out : m ≤ m₀) q.root_measurable q'.root_measurable
    ⟨_, .of_forall q.root_bound⟩ ⟨_, .of_forall q'.root_bound⟩
  have hr (n) : Measurable (planeRead ∘ σ n) := measurable_planeRead.comp (hσ n).measurable
  have hx : MeasurePreserving Prod.fst (μ.prod μ) μ := measurePreserving_fst
  have hy : MeasurePreserving Prod.snd (μ.prod μ) μ := measurePreserving_snd
  have hu : TendstoInMeasure (μ.prod μ) (L.leftRatio s) atTop
      (fun z => q.value (X z.1)) := q.pullback hx hr
  have hv : TendstoInMeasure (μ.prod μ) (L.rightRatio t) atTop
      (fun z => q'.value (X z.2)) := q'.pullback hy hr
  refine ⟨M, hM, L.approximates_of_ratio s t q.bound q'.bound hu hv
    (.of_forall fun _ => q.pos _) (.of_forall fun _ => q'.pos _)
    (unchanged_limit (hσ := hσ) (hX := hX) b h s t hs ht) ?_⟩
  intro a
  filter_upwards [hM a] with z hz
  rw [Real.sqrt_mul (inv_nonneg.mpr (q.pos _).le)]
  exact hz

end Germ

end UniqueCFT.StripWindow
end
