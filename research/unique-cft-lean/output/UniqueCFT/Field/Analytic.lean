module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition.SeparatedKernel
public import Mathlib.Analysis.Analytic.Basic
import IsingI.Universal
import NonzeroQFT.RegularitySeparated
import NonzeroQFT.AngularDensityUniqueness

/-! Real analyticity of the separated kernels of every critical Ising
scaling limit. Ising I constructs analytic germs in selection-test units.
Uniqueness on the open separated locus transfers those germs to every
smooth representative and to every variance normalization. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation MeasureTheory
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (inverseScale IsProbeTangent selectionProbe
  mollifiedDensity separatedJointDensity integral_separatedJointDensity
  isOpen_setOf_injective_config)

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a : ℕ → ℝ}

/-- The canonical regularized density of the selection-test limit represents
the moments in the current comparator interface. -/
private theorem canonical_representation {N : ℕ → ℕ}
    (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ) :
    RepresentsSeparatedMoments μ (mollifiedDensity μ) := by
  obtain ⟨M, hm, hρ⟩ := ht.exists_separatedJointRepresentation
  refine ⟨M, hm, fun n => ⟨?_, ?_⟩⟩
  · exact fun _ hx =>
      (ht.analyticAt_tendsto_mollifiedDensity_of_injective hx).1.contDiffAt.contDiffWithinAt
  · obtain ⟨ρ, hr, hac⟩ := hρ n
    let : ρ.Regular := hr.1
    intro f hf hd
    obtain ⟨hi, he⟩ := hr.2 f hf
    obtain ⟨hi', he'⟩ := integral_separatedJointDensity hac f hi hd
    have ha : (fun x => (separatedJointDensity ρ x : ℂ) * f x) =ᵐ[volume]
        fun x => (mollifiedDensity μ n x : ℂ) * f x := by
      filter_upwards [hr.mollifiedDensity_ae_eq hm hac] with x hx
      rw [hx]
    exact ⟨hi'.congr ha, he.trans (he'.trans (integral_congr_ae ha))⟩

/-- Every variance-normalized weak limit has a family of kernels whose
germs are real analytic at each configuration with distinct insertions. -/
theorem exists_analytic_kernel (hμ : IsSubsequentialScalingLimit ν p a μ) :
    ∃ K : CorrelationKernel, RepresentsSeparatedMoments μ K ∧
      ∀ n, AnalyticOnNhd ℝ (K n) {x | Function.Injective x} := by
  obtain ⟨η, c, _, ht, he⟩ := IsingI.normalized_to_selection hμ
  obtain ⟨N, _, _, hN⟩ := IsingI.selection_real_to_inverse ht
  have ht' : IsProbeTangent ν selectionProbe (inverseScale N) η := hN
  rw [he]
  refine ⟨_, (canonical_representation (ν := ν) ht').rescale c, ?_⟩
  intro n x hx
  exact analyticAt_const.mul (ht'.analyticAt_tendsto_mollifiedDensity_of_injective hx).1

/-- The analyticity conclusion does not depend on the representative
chosen on collision diagonals. -/
theorem separated_kernel_analytic {K : CorrelationKernel}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hK : RepresentsSeparatedMoments μ K)
    (n : ℕ) : AnalyticOnNhd ℝ (K n) {x | Function.Injective x} := by
  obtain ⟨L, hL, hA⟩ := exists_analytic_kernel (ν := ν) hμ
  exact (hA n).congr (isOpen_setOf_injective_config 2 n)
    fun _ hx => hK.eq_on_distinct hL hx

end UniqueCFT
end
