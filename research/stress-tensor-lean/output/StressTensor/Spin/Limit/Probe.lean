module

public import StressTensor.Magnetic
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Lattice
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.MagneticLimit
public import UniqueCFT.Lattice.TwoPoint.TestSum
import UniqueCFT.Lattice.TwoPoint.Test
import UniqueCFT.Limit.TestChange
import UniqueCFT.Analysis.Sampling

/-! Passing from microscopic stability to continuum magnetic moments.
The smearing argument brackets the candidate in variance units. Its
two witnesses may sit at different sites on different meshes. -/

@[expose] public section
noncomputable section
namespace StressTensor.Spin

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {ν : CriticalState} {μ : FieldLaw} {z : ℝ → NormalizationFactor}
    {K : CorrelationKernel} {m : ℕ}

/-- The actual magnetic-only entry, without the volume of a lattice cell. -/
theorem lattice_magnetic (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (ℓ : ℝ × ℝ) (a : ℝ) (q : Fin m → Site) :
    latticeMoment ν z ℓ a Fin.elim0 q Fin.elim0 =
      (z a : ℝ) ^ m * ∫ σ, ∏ i, spinValue σ (q i) ∂ν.val.toMeasure := by
  simp only [latticeMoment, Fin.prod_univ_zero, one_mul, Finset.prod_mul_distrib,
    Fin.prod_const, integral_const_mul]

/-- Microscopic stability at a single physical configuration. The inequalities
control displacements tending to zero independently in every magnetic slot. -/
def StableAt (ν : CriticalState) (z : ℝ → NormalizationFactor) (x : Config 2 m) : Prop :=
  ∀ {a : ℕ → ℝ}, IsVanishingMesh a → ∀ {u v : ℕ → Fin m → Site},
    (∀ i, Tendsto (fun j => latticePoint (a j) (u j i)) atTop (𝓝 (x i))) →
    (∀ i, Tendsto (fun j => latticePoint (a j) (v j i)) atTop (𝓝 (x i))) →
    Tendsto (fun j => (z (a j) : ℝ) ^ m * ((∫ σ, ∏ i, spinValue σ (u j i) ∂ν.val.toMeasure) -
      (∫ σ, ∏ i, spinValue σ (v j i) ∂ν.val.toMeasure))) atTop (𝓝 0)

variable {x : Config 2 m} {a : ℕ → ℝ} {u v : ℕ → Fin m → Site}

/-- Change the units of an increment using the nonzero limiting standard
deviation of the probe. No power law for the normalizing factor is needed. -/
theorem StableAt.probe (h : StableAt ν z x)
    (hl : IsWeakFieldLimit ν (𝓝[>] 0) id z μ) (hn : IsNonzeroLaw μ)
    (p : NormalizationTest) (ha : IsVanishingMesh a)
    (hu : ∀ i, Tendsto (fun j => latticePoint (a j) (u j i)) atTop (𝓝 (x i)))
    (hv : ∀ i, Tendsto (fun j => latticePoint (a j) (v j i)) atTop (𝓝 (x i))) :
    Tendsto (fun j => spinMomentDensity ν p (a j) (u j) - spinMomentDensity ν p (a j) (v j))
      atTop (𝓝 0) := by
  obtain ⟨hp, ht⟩ := full_weak_limit_scale hl hn p
  have ht' : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha.2, Eventually.of_forall ha.1⟩
  have hd := (h ha hu hv).div ((ht.comp ht').pow m) (pow_ne_zero m hp.ne')
  rw [zero_div] at hd
  refine hd.congr fun j => ?_
  simp only [spinMomentDensity, Pi.div_apply, Function.comp_apply, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero m (z (a j)).property.ne'), sub_div]

/-- The normalized laws bracket the limiting kernel. Stability transfers
both estimates to the prescribed tuple, including nongeneric directions. -/
theorem StableAt.limit (h : StableAt ν z x)
    (hl : IsWeakFieldLimit ν (𝓝[>] 0) id z μ) (hn : IsNonzeroLaw μ)
    (hK : RepresentsSeparatedMoments μ K) (hx : Function.Injective x)
    (ha : IsVanishingMesh a)
    (hu : ∀ i, Tendsto (fun j => latticePoint (a j) (u j i)) atTop (𝓝 (x i)))
    (ℓ : ℝ × ℝ) :
    Tendsto (fun j => latticeMoment ν z ℓ (a j) Fin.elim0 (u j) Fin.elim0)
      atTop (𝓝 (K m x)) := by
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  have hμ := (full_scaling_limit_of_weak hl hn p).isSubsequentialScalingLimit ha
  simp only [lattice_magnetic]
  apply transfer_probe hl hn p ha
  apply tendsto_of_bracketing_samples (x := x) (u := u)
    (P := fun j => sampleTuple (a j)) (G := fun j => spinMomentDensity ν p (a j))
  · intro δ ε hδ hε
    exact separated_sample (ν := ν) hμ (hK.rescale _) hx (Metric.ball_mem_nhds x hδ) hε
  intro s hs v hv
  have hm : IsVanishingMesh (a ∘ s) := ⟨fun j => ha.1 _, ha.2.comp hs⟩
  exact h.probe hl hn p hm (u := u ∘ s) (v := v) (fun i => (hu i).comp hs)
    (tendsto_pi_nhds.mp hv)

end StressTensor.Spin
end
