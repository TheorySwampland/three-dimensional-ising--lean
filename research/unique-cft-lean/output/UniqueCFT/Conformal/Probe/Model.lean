module

public import UniqueCFT.Conformal.Probe.GridTail
public import UniqueCFT.Conformal.Probe.Monotone
public import UniqueCFT.Conformal.Probe.LocalWindow

/-! Spatial kernel estimates for local experiments with actual Ising
posteriors. The full input can be on a grid independent of the model. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Mixture.LocalExperiment

open MeasureTheory QFTInfra.Foundation Filter Set Metric Probe
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Lattice.Collision

universe u
variable {ι : Type*} {l : Filter ι} [l.NeBot] {D I : ι → Finset Site}
    {E F Ω : ι → Type*} {B : ι → Type u} [∀ i, Fintype (Ω i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℝ (B i)]
    [∀ i, MeasurableSpace (B i)] [∀ i, BorelSpace (B i)] [∀ i, FiniteDimensional ℝ (B i)]
    {R T : ι → ℝ} {a : ∀ i, ↥(D i) → B i} {b : ∀ i, ↥(I i) → B i}
    {C P L w M W H : ℝ} {ν : CriticalState}
    (e : ∀ i, LocalExperiment (E i) (B i) (F i) (↥(D i) → Bool) (Ω i))
    {V U : Set (Point 2)} {f g : Point 2 → Point 2}
    {A G : Point 2 → Point 2 →L[ℝ] Point 2}
    [IsFiniteMeasure (volume.restrict (f '' U))]

/-- The coefficient W in the velocity budget can also absorb the
microscopic normalization factors in the two magnetic weights. -/
theorem kernel_of_grid_limit
    (p : Parameter.{u} ν P C L)
    (hloc : Overlap.LocalWindows.{u} ν p.γ C p.W p.c p.K p.δ)
    (hw : 0 < w) (hδ : w ≤ p.δ) (hC : 0 < C) (hM : 0 ≤ M)
    (hm : volume.restrict (f '' U) ≤ Sampling.localVolume M)
    (hF : Patch V U f g A G H)
    (hs : ∀ x ∈ U, g x ≠ f x → closedBall x w ⊆ U)
    (hgrid : GridLimit l ν C L w (f '' U) R T a b)
    (hρ : ∀ᶠ i in l, (e i).outsideLaw = Overlap.inputLaw (b i))
    (hp : ∀ᶠ i in l, (e i).prior = Overlap.exteriorPrior (a i))
    (hW : 2 ≤ W) :
    KernelEstimates l (fun i => (e i).outsideLaw) (fun i => (e i).prior)
      (fun i => field ν (D i) (R i)) volume (volume.restrict (f '' U)) U
      (fun i => 2 / R i) axis (line f g) (velocity U f g)
      (p.geometry hw hδ).s (W * H) 8 p.derivativeConstant p.c p.K := by
  have hest := hgrid.estimates p hloc hw hδ hC hM hm hF hs
  have hH := hF.interpolation.nonneg
  exact (hest.mono (mul_nonneg zero_le_two hH)
    (mul_le_mul_of_nonneg_right hW hH)).congr hρ hp

end UniqueCFT.Observation.Mixture.LocalExperiment
end
