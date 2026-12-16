module

public import UniqueCFT.Lattice.Observation.SignalGridMoment
public import UniqueCFT.Lattice.Mirror.Limit
public import UniqueCFT.Observation.MixtureMarginal

/-! Thermodynamic passage of the amplified bound. At fixed observation
geometry and mesh the integrals are finite sums in the cylinder masses,
so the ambient free box can be removed exactly. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gibbs

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open MeasureTheory ProbabilityTheory Filter Mixing Mixture Signal Overlap
open scoped Topology Classical

/-- Restrict a box configuration, using arbitrary fixed spins off the box.
The extension becomes irrelevant once the box contains the support. -/
def boxRestriction (S : Finset Site) (N : ℕ) (ω : BoxConfig N) (i : ↥S) : Bool :=
  extendSpin (box N) ω i.val

def boxMarginal (S : Finset Site) (N : ℕ) : (↥S → Bool) → ℝ :=
  pushMass (gridPrior (box N)) (boxRestriction S N)

private theorem sum_prior_mul {V : Type*} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (F : (V → Bool) → ℝ) :
    ∑ ω, prior J 0 ω * F ω = DSS.average J 0 F := by
  rw [DSS.average, Finset.sum_div]
  refine Finset.sum_congr ?_ fun ω _ => ?_
  · congr! 1
  · exact div_mul_eq_mul_div _ _ _

theorem tendsto_boxMarginal (ν : CriticalState) (S : Finset Site) (ρ : ↥S → Bool) :
    Tendsto (fun N => boxMarginal S N ρ) atTop
      (𝓝 (ν.val.toMeasure.real {σ | ∀ x : ↥S, σ x.val = ρ x})) := by
  let f := fun τ : ↥S → Bool => if τ = ρ then (1 : ℝ) else 0
  let F := fun σ : SpinConfiguration => f (fun i => σ i.val)
  have hF : SpinLocal S F := fun σ τ h => congrArg f (funext fun i => h _ i.property)
  have he : (∫ σ, F σ ∂ν.val.toMeasure) = ν.val.toMeasure.real {σ | ∀ x : ↥S, σ x.val = ρ x} := by
    unfold F
    rw [integral_spinCylinderObservable]
    simp [f, mul_ite]
  rw [← he]
  refine (tendsto_box_average ν hF).congr fun N => ?_
  rw [← sum_prior_mul]
  unfold boxMarginal pushMass gridPrior F f boxRestriction
  refine Finset.sum_congr rfl fun ω _ => ?_
  split <;> simp_all

variable {S : Finset Site} {I : Type*} [Fintype I]

/-- A sensor in the fixed set S, viewed as a sensor on the entire box. -/
def boxSite {N : ℕ} (hN : S ⊆ box N) (a : I → ↥S) (i : I) : ↥(box N) :=
  ⟨(a i).val, hN (a i).property⟩

omit [Fintype I] in
theorem boxSite_injective {N : ℕ} (hN : S ⊆ box N) {a : I → ↥S} (ha : Function.Injective a) :
    Function.Injective (boxSite hN a) :=
  fun _ _ h => ha (Subtype.ext (congrArg (fun x : ↥(box N) => x.val) h))

theorem density_boxMarginal {N : ℕ} (hN : S ⊆ box N) (a : I → ↥S)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : I → E) (t : ℝ) :
    density (boxMarginal S N) (fun ω => t • linear v (spin a) ω) =
      density (gridPrior (box N)) (fun ω => t • linear v (spin (boxSite hN a)) ω) := by
  rw [boxMarginal, density_pushMass]
  congr 1
  funext ω
  change t • linear v (spin a) (boxRestriction S N ω) = _
  unfold linear
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [spin, boxRestriction, extendSpin, dite_eq_left (hN (a i).property), boxSite]

universe u w

/-- Any fixed sparse observation of the infinite free state inherits the
same uniform second moment as in the finite lattice theorem. -/
theorem exists_marginal_second_moment (ν : CriticalState) {L d : ℝ}
    (hL : 0 < L) (hd : 0 < d) (t : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R →
      ∀ {T : Finset Site} {J : Type u} [Fintype J] (a : J → ↥T), Function.Injective a →
        (∀ i j, (latticeRadius ((a j).val - (a i).val) : ℝ) ≤ L * R) →
        ∀ {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
          [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (v : J → E),
          Orthogonal v → (∀ i, ‖v i‖ ^ 2 ≤ d / varianceScale ν R) →
          RpowBound (stdGaussian E)
            (density (fun ρ : ↥T → Bool => ν.val.toMeasure.real {σ | ∀ x : ↥T, σ x.val = ρ x})
              (fun ω => t • linear v (spin a) ω)) 2 K := by
  obtain ⟨K, hK, h⟩ := exists_grid_second_moment.{u,w} ν hL hd t
  refine ⟨K, hK, ?_⟩
  intro R hR T J _ a ha hdiam E _ _ _ _ _ v hv hw
  refine rpowBound_two_of_tendsto (q := boxMarginal T) _ _ (tendsto_boxMarginal ν T) ?_
  filter_upwards [eventually_subset_box T] with N hN
  rw [density_boxMarginal hN a]
  exact h R hR _ (boxSite_injective hN ha) hdiam v hv hw

end UniqueCFT.Observation.Gibbs
end
