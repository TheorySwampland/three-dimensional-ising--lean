module

public import UniqueCFT.Lattice.Even.TupleChange
public import UniqueCFT.Lattice.Even.ParityGrid
public import UniqueCFT.Lattice.Even.Sample.Separated
public import UniqueCFT.Lattice.Even.WickLimit
import UniqueCFT.Analysis.Sampling

/-! Microscopic convergence at every generic tuple and strong L²
convergence on bounded windows, in arbitrary arity. At each mesh we
bracket each insertion using its own parity grid. This keeps all changes
even while imposing no parity assumption on the prescribed samples. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sampling

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel}

/-- The normalized lattice moment converges for arbitrary moving sites
whenever the limiting tuple is separated in each coordinate. -/
theorem tendsto_lattice_moment (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) {k : ℕ} {x : Config 2 k}
    (hx : ∀ d : Fin 3, Function.Injective (fun i => x i d))
    {z : ℕ → Fin k → Site}
    (hz : Tendsto (fun n => sampleTuple (mesh n) (z n)) atTop (𝓝 x)) :
    Tendsto (fun n => spinMomentDensity ν p (mesh n) (z n)) atTop (𝓝 (K k x)) := by
  let P (n : ℕ) (i : Fin k) := parityGrid (hμ.1.1 n) (z n i)
  let Z (n : ℕ) (y : Config 2 k) := fun i => (P n i).site (y i)
  have hcenter (n) : Z n (sampleTuple (mesh n) (z n)) = z n :=
    funext fun i => parityGrid_center (hμ.1.1 n) (z n i)
  have hi : Function.Injective x := fun _ _ he => hx 0 (congrFun he 0)
  have ht : Tendsto (fun n => spinMomentDensity ν p (mesh n)
      (Z n (sampleTuple (mesh n) (z n)))) atTop (𝓝 (K k x)) := by
    apply tendsto_of_bracketing_samples
      (P := fun n y => sampleTuple (mesh n) (Z n y))
      (G := fun n y => spinMomentDensity ν p (mesh n) (Z n y))
      (x := x) (u := fun n => sampleTuple (mesh n) (z n))
    · intro δ ε hδ hε
      exact separated_sample_grid (ν := ν) hμ hK P hi (Metric.ball_mem_nhds x hδ) hε
    intro s hs y hy
    have hm : IsVanishingMesh (mesh ∘ s) :=
      ⟨fun n => hμ.1.1 _, hμ.1.2.comp hs⟩
    have hμ' : IsSubsequentialScalingLimit ν p (mesh ∘ s) μ := ⟨hm, hμ.2.comp hs⟩
    have hd := tendsto_tuple_change (ν := ν) (u := z ∘ s) (v := fun n => Z (s n) (y n))
      hμ' hK hx (tendsto_pi_nhds.mp (hz.comp hs)) (tendsto_pi_nhds.mp hy)
      (fun n i d => parityGrid_even _ _ _ d)
    simpa only [indexedDensity_fin, Function.comp_apply, hcenter] using hd
  simpa only [hcenter] using ht

/-- Any measurable grid selecting a site within one lattice spacing
has the same unsmeared moment limit, including the all-even sampler. -/
theorem tendsto_sampled_moment (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) (P : ∀ n, Grid (mesh n))
    (k : ℕ) (x : Config 2 k) (hx : ∀ d : Fin 3, Function.Injective (fun i => x i d)) :
    Tendsto (fun n => spinMomentDensity ν p (mesh n) ((P n).site ∘ x)) atTop
      (𝓝 (K k x)) :=
  tendsto_lattice_moment (ν := ν) hμ hK hx
    (tendsto_pi_nhds.mpr fun i => tendsto_site hμ.1 P (x i))

/-- Strong L² convergence of the actual sampled moment kernels, without
a collision cutoff and with no scaling covariance assumption. -/
theorem tendsto_sampled_moment_sq_error (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) {R : ℝ} (hR : 0 < R)
    (P : ∀ n, Grid (mesh n)) (k : ℕ) :
    Tendsto (fun n => ∫ x, (spinMomentDensity ν p (mesh n) ((P n).site ∘ x) - K k x) ^ 2
      ∂configurationVolume R k) atTop (𝓝 0) :=
  tendsto_spinMomentDensity_sq_error (ν := ν) hμ hK hR P k
    (fun x hx _ => tendsto_sampled_moment (ν := ν) hμ hK P k x hx)

end UniqueCFT.Sampling
end
