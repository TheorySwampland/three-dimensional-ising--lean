module

public import UniqueCFT.Observation.Entropy.Projection

/-! Finite paths of intermediate signals. The auxiliary observation
space can be enlarged separately for each path, and can vary with the
microscopic index. Only the two endpoint signals and the input must
belong to the original observation space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Mixture

open Filter MeasureTheory ProbabilityTheory

variable {ι : Type*}

/-- A path indexed by patch number, including the initial signal.
The ambient space contains the endpoint report isometrically. -/
structure SignalPath (I E : ι → Type)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] where
  space : ι → Type
  [norm : ∀ i, NormedAddCommGroup (space i)]
  [inner : ∀ i, InnerProductSpace ℝ (space i)]
  [dim : ∀ i, FiniteDimensional ℝ (space i)]
  [meas : ∀ i, MeasurableSpace (space i)]
  [borel : ∀ i, BorelSpace (space i)]
  embed : ∀ i, E i →ₗᵢ[ℝ] space i
  model : ℕ → ∀ i, I i → space i

attribute [instance] SignalPath.norm SignalPath.inner SignalPath.dim SignalPath.meas SignalPath.borel

variable {I E : ι → Type} [∀ i, Fintype (I i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- The path starts at S, ends at T and compares consecutive signals
under a single input U. -/
def SignalPath.Connects (X : SignalPath I E) (S T : ∀ i, I i → E i) (n : ℕ) : Prop :=
  X.model 0 = (fun i => X.embed i ∘ S i) ∧ X.model n = (fun i => X.embed i ∘ T i)

def SignalPath.Step (X : SignalPath I E) (l : Filter ι) (p : ∀ i, I i → ℝ)
    (U : ∀ i, I i → E i) (m : ℕ) (D : ℝ) : Prop :=
  SignalChange l p (fun i => X.embed i ∘ U i) (X.model m) (X.model (m + 1)) D

/-- Global patch count and normalized displacement at each dyadic scale. -/
def LayerPath (l : Filter ι) (p : ∀ i, I i → ℝ) (U S T : ∀ i, I i → E i)
    (C A N h δ : ℝ) (k : ℕ) : Prop :=
  ∃ (X : SignalPath I E) (n : ℕ → ℕ), X.Connects S T (patchOffset n (k + 1)) ∧
    (∀ j ≤ k, (n j : ℝ) ≤ C * N ^ 3) ∧
    ∀ j ≤ k, ∀ t < n j, X.Step l p U (patchOffset n j + t)
      (A * (N * patchRadius j * h) ^ (1 - δ))

/-- The analogous path for a local chart of size M. -/
def WindowPath (l : Filter ι) (p : ∀ i, I i → ℝ) (U S T : ∀ i, I i → E i)
    (C A M h δ : ℝ) : Prop :=
  ∃ (X : SignalPath I E) (n : ℕ), X.Connects S T n ∧ (n : ℝ) ≤ C * M ^ 3 ∧
    ∀ t < n, X.Step l p U t (A * (M ^ 2 * h) ^ (1 - δ))

variable [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    {l : Filter ι} {p : ∀ i, I i → ℝ} {U S T : ∀ i, I i → E i}
    {C A N M h δ : ℝ} {k : ℕ}

theorem LayerPath.change (hp : LayerPath l p U S T C A N h δ k)
    (hA : 0 ≤ A) (hN : 1 ≤ N) (hh : 0 ≤ h) (hδ : 0 ≤ δ) :
    SignalChange l p U S T (C * A * N ^ 4 * (2 : ℝ) ^ k * h ^ (1 - δ)) := by
  obtain ⟨X, n, ⟨h₀, h₁⟩, hn, hstep⟩ := hp
  apply SignalChange.of_embedding X.embed
  have hc := LimL2Bound.global_change (l := l)
    (Γ := fun i => densityMeasure (stdGaussian (X.space i)) (density (p i) (X.embed i ∘ U i)))
    (fun j i y => Real.log (density (p i) (X.model j i) y)) n k hA hN hh hδ hn hstep
  rw [h₀, h₁] at hc
  exact hc

theorem WindowPath.change (hp : WindowPath l p U S T C A M h δ)
    (hA : 0 ≤ A) (hM : 1 ≤ M) (hh : 0 ≤ h) (hδ : 0 ≤ δ) :
    SignalChange l p U S T (C * A * M ^ 5 * h ^ (1 - δ)) := by
  obtain ⟨X, n, ⟨h₀, h₁⟩, hn, hstep⟩ := hp
  apply SignalChange.of_embedding X.embed
  have hc := LimL2Bound.local_change (l := l)
    (Γ := fun i => densityMeasure (stdGaussian (X.space i)) (density (p i) (X.embed i ∘ U i)))
    (fun j i y => Real.log (density (p i) (X.model j i) y)) n hA hM hh hδ hn hstep
  rw [h₀, h₁] at hc
  exact hc

end UniqueCFT.Observation.Mixture
end
