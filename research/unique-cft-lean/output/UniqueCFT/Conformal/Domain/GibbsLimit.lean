module

public import UniqueCFT.Conformal.Domain.Gibbs
public import UniqueCFT.Conformal.Domain.SquareLimit

/-! A lattice cell and a receiving record may change with the mesh.
A uniform two-block comparison and the unconditioned cell moment at
each mesh pass to the receiving marginal in any joint weak limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open MeasureTheory Filter Set Mixing Observation
open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open scoped Topology Classical

/-- A pair of arbitrary spin measurements on two sets of the finite graph. -/
structure CellRecord (X : Type*) where
  sites : Finset Site
  field : ↥sites → ℝ
  cell : Finset ↥sites
  target : Finset ↥sites
  signal : (↥sites → Bool) → ℝ
  read : (↥sites → Bool) → X
  local_signal : SpinLocal cell signal
  local_read : ∀ σ τ, (∀ v ∈ target, σ v = τ v) → read σ = read τ

namespace CellRecord

variable {X : Type*} (P : CellRecord X)

def law [MeasurableSpace X] (P : CellRecord X) : ProbabilityMeasure (ℝ × X) :=
  ProbabilityMeasure.map
    (⟨gibbsLaw (IsingI.Harnack.coupling (graph P.sites)) P.field, inferInstance⟩ :
      ProbabilityMeasure (↥P.sites → Bool)) (fun σ => (P.signal σ, P.read σ))

def second : ℝ :=
  DSS.average (IsingI.Harnack.coupling (graph P.sites)) P.field (fun σ => P.signal σ ^ 2)

def Separated (b k : ℕ) : Prop :=
  ∃ (o : Site) (r : ℕ), b ≤ r ∧
    (∀ i ∈ P.cell, latticeRadius (i.val - o) ≤ k * r) ∧
    (∀ i ∈ P.cell, ∀ j ∈ P.target, r ≤ latticeRadius (j.val - i.val))

variable [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- Uniform control on all limiting pairs. The receiving record may
contain arbitrarily many sites and its size need not be bounded. -/
theorem exists_limit_bound (ν : CriticalState) (k : ℕ) (hk : 0 < k) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 1 ≤ C ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
        (p : Ω → X) (F : Ω → ℝ), Measurable p → Measurable F →
      ∀ (P : ℕ → CellRecord X) (a : ℕ → ℝ) (B : ℝ),
        Tendsto (fun n => (P n).law) atTop (𝓝 (μ.map (fun ω => (F ω, p ω)))) →
        Tendsto a atTop (𝓝 B) →
        (∀ᶠ n in atTop, (P n).Separated b k ∧ C * (P n).second ≤ a n ^ 2) →
        ConditionalSecond μ.toMeasure p F B := by
  obtain ⟨b, C, hb, hC, he⟩ := exists_conditionalSecond (X := X) ν k hk
  refine ⟨b, C, hb, hC, ?_⟩
  intro Ω _ μ p F hp hf P a B ht ha h
  apply conditionalSecond_of_tendsto hp hf ht ha
  filter_upwards [h] with n hn
  obtain ⟨⟨o, r, hr, hs, ht'⟩, hB⟩ := hn
  have hh := he (P n).sites o r hr (P n).cell (P n).target hs ht' (P n).field
    (P n).signal (P n).read (P n).local_signal (P n).local_read (a n) hB
  have hm := measurable_of_countable (P n).read
  have hm' := measurable_of_countable (P n).signal
  exact (squareTest_map_iff hm hm').mpr (hh.squareTest hm hm')

end CellRecord
end UniqueCFT.Diamond.Domain
end
