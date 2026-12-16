module

public import UniqueCFT.Lattice.Contact.HitWindow
public import UniqueCFT.Lattice.Observation.ContactWindow

/-! The comparison for local data in the original lattice coordinates.
A common field can depend arbitrarily on the exterior data. The only
analytic input remaining here is the moment estimate for the experiment. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Observation RandomCurrent MeasureTheory ProbabilityTheory Filter
open IsingI.Harnack
open scoped RealInnerProductSpace
open Contact

variable {B ι E : Type*} [MeasurableSpace B] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    (G : RandomCurrent.Graph V L) {H : B → V → ℝ} (mH : ∀ i, Measurable fun z => H z i)
    (x : V) (r : ι → V) {w : ι → E} (hw : Signal.Orthogonal w)
    {ρ : Measure B} [IsProbabilityMeasure ρ] {g : B × E → ℝ}
    {ν : CriticalState} {D b s : ℕ} {a : Site → V} {o : Site} {C K K₀ p : ℝ}

include hw in
/-- Uniformly in an external network, the probability of hitting a lattice
patch is controlled by the sum of the actual single-site probabilities in
its larger even receiver. The two geometric inputs are available together
from `exists_hit_window`. -/
theorem hit_le_receiver (hb : 4 * D ≤ b) (hC : 1 ≤ C)
    (hm : HitBound ν b D C) (h4 : WindowFourth ν (3 * D) b K₀)
    (hs : 0 < s) (hwin : Intact (coupling G) a o (b * s))
    {J : Finset V} (hJ : J ⊆ window a o s) (hx : Outside a o (b * s) x)
    (hH : ∀ᵐ u ∂ρ, ∀ i, latticeRadius (i - o) ≤ b * s → H u (a i) = 0)
    (he : (pinnedExperiment (coupling G) x r w H mH).Estimates ρ g p K) :
    let μ := densityMeasure (ρ.prod (stdGaussian E)) g
    let M := max K K₀
    meanHit G x r μ H w J ≤ M ^ 2 * (C * M ^ 2) *
      ((∑ i ∈ receiver a o D s, meanHit G x r μ H w {i}) / volumeScale ν s) ^ (rate p ^ 4) := by
  rw [receiver_eq_map hwin hb]
  refine hit_le_window G mH x r hw h4 hs (hwin.windowEmbedding (coupling_nonneg _))
    J _ innerReceiver_radius (fun i hi => hx i.val hi.le) ?_ hC he ?_
  · filter_upwards [hH] with u hu
    exact fun i hi => hu i.val hi.le
  · filter_upwards [hH] with u hu
    rw [← receiver_eq_map hwin hb]
    exact hm G a o s hs hwin x (H u) J hx hu hJ

end UniqueCFT.Erasure
end
