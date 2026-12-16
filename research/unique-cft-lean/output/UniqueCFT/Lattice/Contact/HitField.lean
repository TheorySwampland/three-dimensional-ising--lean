module

public import UniqueCFT.Lattice.Contact.HitObservation
public import UniqueCFT.Lattice.Observation.HitLaw

/-! A common distribution of real fields lets all local experiments
and the one global projection estimate refer to the same observables.
The auxiliary sample spaces used in their representations may differ. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Observation MeasureTheory ProbabilityTheory Filter
open IsingI.Harnack Contact
open scoped RealInnerProductSpace

variable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    (G : RandomCurrent.Graph V L) (x : V) (μ : Measure (V → ℝ))

/-- The annealed probability that the terminal cluster intersects J. -/
def fieldHit (J : Finset V) : ℝ :=
  ∫ f, opposite (coupling G) f x (hit G x J) ∂μ

theorem fieldHit_nonneg (J : Finset V) : 0 ≤ fieldHit G x μ J := by
  apply integral_nonneg
  intro f
  exact Mixture.pairMean_nonneg _ _ _ (pinnedLaw_nonneg _ _ _ _) (pinnedLaw_nonneg _ _ _ _)
    (hit_nonneg _ _ _)

theorem measurable_opposite (J : V → V → ℝ) (x : V)
    (F : (V → Bool) → (V → Bool) → ℝ) :
    Measurable (fun f => opposite J f x F) := by
  unfold opposite Mixture.pairMean
  refine Finset.measurable_sum _ fun σ _ => Finset.measurable_sum _ fun τ _ => ?_
  exact ((measurable_pinnedLaw J x (H := id) (fun i => measurable_pi_apply i) true σ).mul
    (measurable_pinnedLaw J x (H := id) (fun i => measurable_pi_apply i) false τ)).mul_const _

theorem fieldHit_map {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    {X : Ω → V → ℝ} (hX : Measurable X) (J : Finset V) :
    fieldHit G x (ρ.map X) J = ∫ z, opposite (coupling G) (X z) x (hit G x J) ∂ρ :=
  integral_map hX.aemeasurable (measurable_opposite _ _ _).aestronglyMeasurable

variable {B ι E : Type*} [MeasurableSpace B] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {H : B → V → ℝ} (mH : ∀ i, Measurable fun z => H z i)
    (r : ι → V) {w : ι → E} (hw : Signal.Orthogonal w)
    {ρ : Measure B} [IsProbabilityMeasure ρ] {g : B × E → ℝ}
    {ν : CriticalState} {D b s : ℕ} {a : Site → V} {o : Site} {C K K₀ p : ℝ}

include mH in
omit [FiniteDimensional ℝ E] in
theorem fieldHit_updated (w : ι → E) (P : Measure (B × E))
    (hμ : μ = P.map (updated H r w)) (J : Finset V) :
    fieldHit G x μ J = meanHit G x r P H w J := by
  rw [hμ]
  exact fieldHit_map G x P (Measurable.of_eval (measurable_updated mH r w)) J

include hw in
/-- Use a local representation of the field law for the hit estimate.
Only the estimates from that local experiment occur in its constant. -/
theorem fieldHit_le_receiver (hb : 4 * D ≤ b) (hC : 1 ≤ C)
    (hm : HitBound ν b D C) (h4 : WindowFourth ν (3 * D) b K₀)
    (hs : 0 < s) (hwin : Intact (coupling G) a o (b * s))
    {J : Finset V} (hJ : J ⊆ window a o s) (hx : Outside a o (b * s) x)
    (hH : ∀ᵐ u ∂ρ, ∀ i, latticeRadius (i - o) ≤ b * s → H u (a i) = 0)
    (he : (pinnedExperiment (coupling G) x r w H mH).Estimates ρ g p K)
    (hμ : μ = (densityMeasure (ρ.prod (stdGaussian E)) g).map (updated H r w)) :
    let M := max K K₀
    fieldHit G x μ J ≤ M ^ 2 * (C * M ^ 2) *
      (∑ i ∈ receiver a o D s, fieldHit G x μ {i} / volumeScale ν s) ^ (rate p ^ 4) := by
  simp only [fieldHit_updated G x μ mH r w _ hμ, ← Finset.sum_div]
  exact hit_le_receiver G mH x r hw hb hC hm h4 hs hwin hJ hx hH he

end UniqueCFT.Erasure
end
