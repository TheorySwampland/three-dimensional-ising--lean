module

public import UniqueCFT.Analysis.Rigidity.Newton.Pattern
public import UniqueCFT.Analysis.Rigidity.NewtonData

/-! The three induction statements for resolving a compact interval
of slopes of bounded angular order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Filter Set Hadamard
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Solves (A : Set E) (m : ℕ) : Prop :=
  ∀ {a : E} {f : (E × ℝ) × ℝ → ℝ} {L U : ℝ}, a ∈ A →
    (∀ᶠ y in 𝓝 a, y ∈ A → Detects A y) → L < U →
    (∀ u ∈ Icc L U, AnalyticAt ℝ f ((a,0),u)) →
    f ((a,0),L) ≠ 0 → f ((a,0),U) ≠ 0 →
    (∀ u ∈ Icc L U, ∃ k ≤ m, jet f k ((a,0),u) ≠ 0) →
    ∃ᶠ y in 𝓝 a, y ∈ A ∧ Nonempty (Pattern f y L U m)

def LocalPattern (A : Set E) (f : (E × ℝ) × ℝ → ℝ) (a : E) (u L U : ℝ) (m : ℕ) : Prop :=
  ∃ l w, l ∈ Icc L U ∧ w ∈ Icc L U ∧ l < w ∧ Icc l w ∈ 𝓝[Icc L U] u ∧
    ∀ᶠ y in 𝓝 a, y ∈ A → ∃ᶠ z in 𝓝 y, z ∈ A ∧ Nonempty (Pattern f z l w m)

def CenterPattern (f : (E × ℝ) × ℝ → ℝ) (a : E) (m : ℕ) : Prop :=
  ∃ ρ > (0:ℝ), ∃ P : Pattern f a (-ρ) ρ (m+1), ∀ b ∈ P.B, b (a,0) = 0

end UniqueCFT.Rigidity.Newton
end
