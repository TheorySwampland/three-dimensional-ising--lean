module

public import UniqueCFT.Observation.CellLimit
public import UniqueCFT.Observation.CellTable
public import UniqueCFT.Observation.MaskReplacementLimit
public import UniqueCFT.Observation.FiniteDifference.Limit

/-! Microscopic limit at fixed observation parameters. A single index can
be chosen for all densities, masks, annuli and cells. The finite likelihood
calculation takes place before passing to the limiting characteristic
function, so no logarithm of a continuum density is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Tiling.MaskedContrast

open MeasureTheory Filter Topology

variable {N M K : ℕ} {ι : Type*} {Ω X : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (X i)]

/-- Information about the global likelihood and the target quotient.
The two deformed densities need not have any mutual absolute continuity
outside their common reference measure. -/
structure LimDensity (s : Scale) (l : Filter ι) (μ : ∀ i, Measure (Ω i))
    (D : ∀ i, MaskedContrast N M K (Ω i)) (Γ : ∀ i, Measure (X i))
    (u v w f : ∀ i, X i → ℝ) (Y : ∀ i, Ω i → X i) (B Q : ℝ) : Prop where
  base : ∀ᶠ i in l, IsDensity (Γ i) (u i)
  plus : ∀ᶠ i in l, IsDensity (Γ i) (v i)
  minus : ∀ᶠ i in l, IsDensity (Γ i) (w i)
  plusBound : LimLogSquareBound l Γ u v (B * s.N ^ 4 * s.L * s.h ^ (1 - s.δ))
  minusBound : LimLogSquareBound l Γ u w (B * s.N ^ 4 * s.L * s.h ^ (1 - s.δ))
  test : ∀ᶠ i in l, AEMeasurable (f i) (Γ i)
  report : ∀ᶠ i in l, MeasurePreserving (Y i) (μ i) (densityMeasure (Γ i) (u i))
  full : ∀ᶠ i in l, (D i).full (cube (2 ^ K)) =ᵐ[μ i]
    fun x => Real.log (v i (Y i x)) - Real.log (w i (Y i x))
  limit : Tendsto (fun i =>
    (expectation (Γ i) (v i) (Real.cos ∘ f i) - expectation (Γ i) (w i) (Real.cos ∘ f i)) /
      (2 * s.h)) l (𝓝 Q)

variable {s : Scale} {l : Filter ι} {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {D : ∀ i, MaskedContrast N M K (Ω i)} {G : ∀ i, Position → ℝ → Ω i → ℝ}
    {Γ : ∀ i, Measure (X i)} {u v w f : ∀ i, X i → ℝ} {Y : ∀ i, Ω i → X i}
    {A P B J C A₀ P₀ B₀ Q τ : ℝ}

/-- The same finite model witnesses all parts of the table, including
the priority telescope and the two signed likelihood comparisons. -/
theorem eventually_controlledTable_of_limit
    (hN : s.N = N) (hM : s.M = M) (hL : layerRadius K = s.L)
    (hB : 960 ≤ B) (hb : MomentBudget s B A P J C)
    (hB₀ : B₀ < B) (hA₀ : A₀ < A) (hP₀ : P₀ * (1 + (2 : ℝ) ^ s.β) < P)
    (hd : LimDensity s l μ D Γ u v w f Y B₀ Q)
    (hr : LimReplacement s l μ D B₀)
    (hm : LimGridMoment s l μ D (fun i => f i ∘ Y i) G A₀ P₀)
    (hx : ∀ᶠ i in l, (D i).GridMixing s (μ i) (f i ∘ Y i) (G i) J C)
    (hτ : 0 < τ) :
    ∀ᶠ i in l, s.ControlledTable B τ Q
      ((D i).table s (μ i) (Real.cos ∘ f i ∘ Y i)) := by
  have hn := s.N_pos
  have hl := s.L_pos
  have hh := s.hh
  have hE : B₀ * s.N ^ 4 * s.L * s.h ^ (1 - s.δ) <
      B * s.N ^ 4 * s.L * s.h ^ (1 - s.δ) := by gcongr
  filter_upwards [hd.base, hd.plus, hd.minus, hd.plusBound.eventually hE,
    hd.minusBound.eventually hE, hd.test, hd.report, hd.full,
    Metric.tendsto_nhds.mp hd.limit τ hτ, hr.eventually hB₀,
    hm.eventually (C := C) hA₀ hP₀, hx] with i hu hv hw hv' hw' hf hy ht hQ hr' hm' hx'
  rw [dist_comm, Real.dist_eq] at hQ
  exact controlled_grid_of_density hN hM hB hL hb hr' hm' hx' hu hv hw
    (hv' hu hv) (hw' hu hw) hf hy ht hQ.le

/-- The finite table interface used in the subsequent observation regime.
The uniform constants are fixed before the microscopic tolerance. -/
theorem exists_controlledTable_of_limit [l.NeBot]
    (hN : s.N = N) (hM : s.M = M) (hL : layerRadius K = s.L)
    (hB : 960 ≤ B) (hb : MomentBudget s B A P J C)
    (hB₀ : B₀ < B) (hA₀ : A₀ < A) (hP₀ : P₀ * (1 + (2 : ℝ) ^ s.β) < P)
    (hd : LimDensity s l μ D Γ u v w f Y B₀ Q)
    (hr : LimReplacement s l μ D B₀)
    (hm : LimGridMoment s l μ D (fun i => f i ∘ Y i) G A₀ P₀)
    (hx : ∀ᶠ i in l, (D i).GridMixing s (μ i) (f i ∘ Y i) (G i) J C) :
    ∀ τ : ℝ, 0 < τ → ∃ T : Table, s.ControlledTable B τ Q T := by
  intro τ hτ
  obtain ⟨i, hi⟩ := (eventually_controlledTable_of_limit hN hM hL hB hb hB₀ hA₀ hP₀
    hd hr hm hx hτ).exists
  exact ⟨_, hi⟩

end UniqueCFT.Observation.Tiling.MaskedContrast
end
