module

public import UniqueCFT.Observation.MaskLogTable
public import UniqueCFT.Observation.CellBudget

/-! Supply the witness used by the observation regime directly from a
microscopic family of global and local log likelihoods. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Tiling.MaskedLog

open Filter MeasureTheory QFTInfra.Foundation

variable {N M K : ℕ} {ι : Type} {Ω X : ι → Type}
    [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (X i)]
    {s : Scale} {l : Filter ι} [l.NeBot]
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {D : ∀ i, MaskedLog N M K (Ω i)} {G : ∀ i, Position → ℝ → Ω i → ℝ}
    {Γ : ∀ i, Measure (X i)} {u v w f : ∀ i, X i → ℝ} {Y : ∀ i, Ω i → X i}
    {Q C J c₀ : ℝ} {b : Point 2}

/-- Constants are kept independent of N, M, K and h. At a fixed window
only the finite family of actually used masks and balls is required. -/
def gridWitness (c : GridConstant)
    (hN : s.N = N) (hM : s.M = M) (hL : layerRadius K = s.L)
    (hsmall : s.h * s.L ≤ 1 / 8) (hc : 2 * (s.h * s.L) ≤ c₀)
    (hb : sqLength b = s.h ^ 2) (hδ : s.δ ≤ 1) (hC : 0 ≤ C)
    (hA : C * (2 : ℝ) ^ (1 - s.δ) ≤ c.contrast)
    (hB : 4 * C * (3 : ℝ) ^ (1 - s.δ) ≤ c.likelihood) (hJ : 2 * J ≤ c.likelihood)
    (hd : Deformation s l μ D C c₀)
    (hp : Screening s l μ D b J) (hn : Screening s l μ D (-b) J)
    (hobs : MaskedContrast.LimDensity s l μ (fun i => (D i).contrast b)
      Γ u v w f Y c.likelihood Q)
    (hF : ∀ᶠ i in l, MemLp (f i ∘ Y i) 2 (μ i))
    (he : ∀ p : ↥(grid N K), p.val ∉ frozen N M K → p.val.1 = 0 → ∀ᶠ i in l, G i p 2 = 0)
    (hu : ∀ p : ↥(grid N K), p.val ∉ frozen N M K → p.val.1 = 0 →
      ∀ r : ℝ, s.TestRadius r →
        LimL2Bound l μ (fun i x => f i (Y i x) - G i p r x) (c.ball * r ^ s.β))
    (hx : ∀ᶠ i in l, ((D i).contrast b).GridMixing s (μ i) (f i ∘ Y i) (G i)
      c.mixing c.separation) :
    GridWitness s c Q where
  N := N
  M := M
  K := K
  mesh := hN
  width := hM
  radius := hL
  ι := ι
  l := l
  Ω := Ω
  X := X
  μ := μ
  D i := (D i).contrast b
  Γ := Γ
  u := u
  v := v
  w := w
  f := f
  Y := Y
  G := G
  density := hobs
  replacement := hd.replacement hN hL hsmall hc hδ hC hB hb hJ hp hn
  moment := hd.gridMoment hN hL hsmall hc hb hC hA hF he hu
  mixing := hx

end UniqueCFT.Observation.Tiling.MaskedLog
end
