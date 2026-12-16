module

public import UniqueCFT.Observation.MaskLogLimit
public import UniqueCFT.Observation.CellLimitTable

/-! Build the finite observation tables from single-sign screening and
deformation on the actual masked inputs. The only remaining size
estimates for the test are on the linear observation and its restrictions
to the finitely many dyadic balls. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Tiling.MaskedLog

open Filter MeasureTheory QFTInfra.Foundation

variable {N M K : ℕ} {ι : Type*} {Ω X : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (X i)]
    {s : Scale} {l : Filter ι} {μ : ∀ i, Measure (Ω i)} {D : ∀ i, MaskedLog N M K (Ω i)}
    {G : ∀ i, Position → ℝ → Ω i → ℝ} {F : ∀ i, Ω i → ℝ}
    {A B C P J Q A₀ B₀ C₀ P₀ J₀ c₀ : ℝ} {b : Point 2}

/-- The masked bounds and the exterior bound use the same deformation
estimate at different spatial scales. -/
theorem Deformation.gridMoment (hd : Deformation s l μ D C₀ c₀)
    (hN : s.N = N) (hL : layerRadius K = s.L)
    (hsmall : s.h * s.L ≤ 1 / 8) (hc : 2 * (s.h * s.L) ≤ c₀)
    (hb : sqLength b = s.h ^ 2) (hC : 0 ≤ C₀) (hA : C₀ * (2 : ℝ) ^ (1 - s.δ) ≤ A₀)
    (hF : ∀ᶠ i in l, MemLp (F i) 2 (μ i))
    (he : ∀ p : ↥(grid N K), p.val ∉ frozen N M K → p.val.1 = 0 → ∀ᶠ i in l, G i p 2 = 0)
    (hu : ∀ p : ↥(grid N K), p.val ∉ frozen N M K → p.val.1 = 0 →
      ∀ u : ℝ, s.TestRadius u →
        LimL2Bound l μ (fun i x => F i x - G i p u x) (P₀ * u ^ s.β)) :
    MaskedContrast.LimGridMoment s l μ (fun i => (D i).contrast b) F G A₀ P₀ := by
  have hA' : 0 ≤ A₀ := (by positivity : 0 ≤ C₀ * (2 : ℝ) ^ (1 - s.δ)).trans hA
  exact ⟨hF, hd.boundary hc hb (hA.trans (by linarith)),
    hd.masked hN hL hsmall hc hA hb, he, hu⟩

variable [∀ i, IsProbabilityMeasure (μ i)] {Γ : ∀ i, Measure (X i)}
    {u v w f : ∀ i, X i → ℝ} {Y : ∀ i, Ω i → X i}

/-- A single finite grid at fixed observation parameters. The two local
observations in each switch are coupled, and may be dependent. The
precision is chosen only after the uniform constants have been fixed. -/
theorem exists_controlledTable [l.NeBot]
    (hN : s.N = N) (hM : s.M = M) (hL : layerRadius K = s.L)
    (hsmall : s.h * s.L ≤ 1 / 8) (hc : 2 * (s.h * s.L) ≤ c₀)
    (hb : sqLength b = s.h ^ 2) (hδ : s.δ ≤ 1) (hC : 0 ≤ C₀)
    (hB : 960 ≤ B) (hbudget : MomentBudget s B A P J C)
    (hB₀ : B₀ < B) (hA₀ : A₀ < A) (hP₀ : P₀ * (1 + (2 : ℝ) ^ s.β) < P)
    (hA : C₀ * (2 : ℝ) ^ (1 - s.δ) ≤ A₀)
    (hb₀ : 4 * C₀ * (3 : ℝ) ^ (1 - s.δ) ≤ B₀) (hJ : 2 * J₀ ≤ B₀)
    (hd : Deformation s l μ D C₀ c₀)
    (hp : Screening s l μ D b J₀) (hn : Screening s l μ D (-b) J₀)
    (hobs : MaskedContrast.LimDensity s l μ (fun i => (D i).contrast b) Γ u v w f Y B₀ Q)
    (hF : ∀ᶠ i in l, MemLp (f i ∘ Y i) 2 (μ i))
    (he : ∀ p : ↥(grid N K), p.val ∉ frozen N M K → p.val.1 = 0 → ∀ᶠ i in l, G i p 2 = 0)
    (hu : ∀ p : ↥(grid N K), p.val ∉ frozen N M K → p.val.1 = 0 →
      ∀ r : ℝ, s.TestRadius r →
        LimL2Bound l μ (fun i x => f i (Y i x) - G i p r x) (P₀ * r ^ s.β))
    (hx : ∀ᶠ i in l, ((D i).contrast b).GridMixing s (μ i) (f i ∘ Y i) (G i) J C) :
    ∀ τ : ℝ, 0 < τ → ∃ T : Table, s.ControlledTable B τ Q T :=
  MaskedContrast.exists_controlledTable_of_limit hN hM hL hB hbudget hB₀ hA₀ hP₀ hobs
    (hd.replacement hN hL hsmall hc hδ hC hb₀ hb hJ hp hn)
    (hd.gridMoment hN hL hsmall hc hb hC hA hF he hu) hx

end UniqueCFT.Observation.Tiling.MaskedLog
end
