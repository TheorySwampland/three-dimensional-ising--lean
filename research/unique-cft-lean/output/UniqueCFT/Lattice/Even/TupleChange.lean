module

public import UniqueCFT.Lattice.Even.PointChange

/-! Changing all coordinates of a tuple of insertions by even displacements
which vanish after rescaling. The coordinate projections only need to be
injective in the limiting configuration. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sampling

open Filter QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {ι : Type} [Fintype ι]

theorem tendsto_tuple_change (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) {x : ι → Point 2}
    (hx : ∀ d : Fin 3, Function.Injective (fun i => x i d))
    {u v : ℕ → ι → Site}
    (hu : ∀ i, Tendsto (fun n => latticePoint (mesh n) (u n i)) atTop (𝓝 (x i)))
    (hv : ∀ i, Tendsto (fun n => latticePoint (mesh n) (v n i)) atTop (𝓝 (x i)))
    (he : ∀ n i d, Even (v n i d - u n i d)) :
    Tendsto (fun n => indexedDensity ν p (mesh n) (u n) - indexedDensity ν p (mesh n) (v n))
      atTop (𝓝 0) := by
  classical
  let z (S : Finset (ι × Fin 3)) (n : ℕ) (i : ι) (d : Fin 3) :=
    if (i, d) ∈ S then v n i d else u n i d
  have hz (S : Finset (ι × Fin 3)) (i : ι) :
      Tendsto (fun n => latticePoint (mesh n) (z S n i)) atTop (𝓝 (x i)) := by
    refine tendsto_pi_nhds.mpr fun d => ?_
    by_cases h : (i, d) ∈ S
    · simpa only [latticePoint, z, h, ite_true] using tendsto_pi_nhds.mp (hv i) d
    · simpa only [latticePoint, z, h, ite_false] using tendsto_pi_nhds.mp (hu i) d
  have hall (S : Finset (ι × Fin 3)) :
      Tendsto (fun n => indexedDensity ν p (mesh n) (u n) -
        indexedDensity ν p (mesh n) (z S n)) atTop (𝓝 0) := by
    induction S using Finset.induction_on with
    | empty =>
      have h0 (n) : z ∅ n = u n := by funext i d; simp [z]
      simp only [h0, sub_self, tendsto_const_nhds]
    | @insert c S hc ih =>
      have hd := tendsto_point_change (ν := ν) hμ hK c.1 c.2 (hx c.2) (hz S)
        (hz (insert c S)) (fun n i d h => by
          have hn : (i, d) ≠ c := by
            intro h'
            subst c
            exact h.elim (fun h₁ => h₁ rfl) (fun h₂ => h₂ rfl)
          simp [z, hn]) (fun n => by
          simpa only [z, Prod.mk.eta, hc, ite_false, Finset.mem_insert_self, ite_true] using
            he n c.1 c.2)
      simpa only [add_zero, sub_add_sub_cancel] using ih.add hd
  have hfinal (n) : z Finset.univ n = v n := by funext i d; simp [z]
  simpa only [hfinal] using hall Finset.univ

/-- In particular, any two all-even samples approaching the same generic
configuration give asymptotically identical lattice moment densities. -/
theorem tendsto_even_difference (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) {k : ℕ} {x : Config 2 k}
    (hx : ∀ d : Fin 3, Function.Injective (fun i => x i d))
    {u v : ℕ → Fin k → Site}
    (hu : Tendsto (fun n => sampleTuple (mesh n) (u n)) atTop (𝓝 x))
    (hv : Tendsto (fun n => sampleTuple (mesh n) (v n)) atTop (𝓝 x))
    (heu : ∀ n i d, Even (u n i d)) (hev : ∀ n i d, Even (v n i d)) :
    Tendsto (fun n => spinMomentDensity ν p (mesh n) (u n) -
      spinMomentDensity ν p (mesh n) (v n)) atTop (𝓝 0) := by
  simpa only [indexedDensity_fin] using
    tendsto_tuple_change (ν := ν) (u := u) (v := v) hμ hK hx
      (tendsto_pi_nhds.mp hu) (tendsto_pi_nhds.mp hv)
      (fun n i d => (hev n i d).sub (heu n i d))

end UniqueCFT.Sampling
end
