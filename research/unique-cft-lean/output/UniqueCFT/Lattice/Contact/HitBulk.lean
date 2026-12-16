module

public import UniqueCFT.Lattice.Contact.HitField
public import UniqueCFT.Lattice.Contact.HitSum

/-! The common full-field law can be realized by a single experiment
for the terminal projection. Its quadratic bound controls the total
normalized hit mass over every covered set of vertices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Observation MeasureTheory ProbabilityTheory Filter
open IsingI.Harnack IsingI.BoxHit Contact
open scoped RealInnerProductSpace

variable {B ι E Ω : Type*} [MeasurableSpace B] [Fintype ι] [Fintype Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    (G : RandomCurrent.Graph V L) (x : V) (μ : Measure (V → ℝ))
    {H : B → V → ℝ} (mH : ∀ i, Measurable fun b => H b i)
    (r : ι → V) {w : ι → E} (hw : Signal.Orthogonal w)
    {S T U : Finset V} {ρ : Measure B} [IsProbabilityMeasure ρ]
    {ν : CriticalState} {s K : ℕ} {C δ A : ℝ}

include hw mH in
/-- No disjointness or exact multiplicity assumption is imposed on
the observation directions assigned to a given site. -/
theorem fieldHit_bulk (hx : x ∈ S) (hr : ∀ i, r i ∈ T) (hC : 0 < C)
    (hcross : ∀ᵐ b ∂ρ, Mixing.CrossRatioBound (Mixing.blockWeight
      (coupling G) (H b) S T) C)
    (q : B → Ω → ℝ) (Y : Ω → E) (mq : ∀ j, Measurable fun b => q b j)
    (hq : ∀ b j, 0 ≤ q b j) (sq : ∀ b, ∑ j, q b j = 1)
    (hμ : μ = (densityMeasure (ρ.prod (stdGaussian E))
      (Mixture.conditionalDensity q Y)).map (updated H r w))
    (hs : 0 < s) (hδ : 0 < δ) (hA : 0 ≤ A)
    (hcard : (U.card : ℝ) ≤ A * (K : ℝ)^3 * (s : ℝ)^3)
    (hc : ∀ v ∈ U, ∃ i, r i = v ∧ δ ≤ (s : ℝ)^3 * density ν s * ‖w i‖^2) :
    (∑ v ∈ U, fieldHit G x μ {v} / volumeScale ν s) ≤
      Real.sqrt (A / δ) * |Real.log C| / 2 * (K : ℝ)^(3 / 2 : ℝ) := by
  refine sum_cover_le (F := fun v => fieldHit G x μ {v}) (L := Real.log C)
    (fun i => sq_nonneg ‖w i‖) ?_ hs hδ hA hcard hc
  simp only [fieldHit_updated G x μ mH r w _ hμ]
  exact sum_sq_hit_conditional G mH x r hw hx hr hC hcross q Y mq hq sq

end UniqueCFT.Erasure
end
