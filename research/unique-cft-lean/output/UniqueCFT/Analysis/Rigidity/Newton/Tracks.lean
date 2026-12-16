module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Angular comparison data on a closed sector. All functions use the
same physical radius. A track becomes analytic after a finite integral
power substitution in that radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Metric Filter
open scoped Topology

abbrev Track (E : Type*) := E × ℝ → ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Branch (b : Track E) (a : E) : Prop :=
  ∃ d : ℕ, 0 < d ∧ AnalyticAt ℝ (fun z : E × ℝ => b (z.1,z.2^d)) (a,0)

structure Targets (v : (E × ℝ) × ℝ → ℝ) (a : E) (L U : ℝ) where
  B : Finset (Track E)
  left : (fun _ => L) ∈ B
  right : (fun _ => U) ∈ B
  branch : ∀ b ∈ B, Branch b a
  inside : ∃ δ > (0:ℝ), ∀ y ∈ ball a δ, ∀ r ∈ Ioc (0:ℝ) δ,
    ∀ b ∈ B, b (y,r) ∈ Icc L U
  uniform : ∃ δ > (0:ℝ), ∀ K : ℝ, 1 ≤ K → ∃ C ≥ (1:ℝ),
    ∀ y ∈ ball a δ, ∀ r ∈ Ioc (0:ℝ) δ, ∀ u ∈ Icc L U,
    ∀ z ∈ ball a δ, ∀ s ∈ Ioc (0:ℝ) r, ∀ w ∈ Icc L U,
    (∀ b ∈ B, |w-b (z,s)| ≤ K*|u-b (y,r)|) →
    |v ((z,s),w)| ≤ C*|v ((y,r),u)|
  short : ∃ D ≥ (1:ℝ), ∃ α ∈ Ioc (0:ℝ) 1, ∃ δ > (0:ℝ),
    ∀ y ∈ ball a δ, ∀ r ∈ Ioc (0:ℝ) δ, ∀ u ∈ Icc L U,
    r ≤ D*|v ((y,r),u)|^α ∨
      ∃ b ∈ B, v ((y,r),b (y,r)) = 0 ∧ |u-b (y,r)| ≤ D*|v ((y,r),u)|^α ∧
        ∀ c ∈ B, |u-b (y,r)| ≤ D*|u-c (y,r)|

theorem Targets.compare {v : (E × ℝ) × ℝ → ℝ} {a : E} {L U : ℝ} (p : Targets v a L U) : ∀ K : ℝ, 1 ≤ K → ∃ C ≥ (1:ℝ), ∃ δ > (0:ℝ),
    ∀ y ∈ ball a δ, ∀ r ∈ Ioc (0:ℝ) δ, ∀ u ∈ Icc L U,
    ∀ z ∈ ball a δ, ∀ s ∈ Ioc (0:ℝ) r, ∀ w ∈ Icc L U,
    (∀ b ∈ p.B, |w-b (z,s)| ≤ K*|u-b (y,r)|) →
    |v ((z,s),w)| ≤ C*|v ((y,r),u)| := by
  intro K hK
  obtain ⟨δ,hδ,h⟩ := p.uniform
  obtain ⟨C,hC,hu⟩ := h K hK
  exact ⟨C,hC,δ,hδ,hu⟩

end UniqueCFT.Rigidity.Newton
end
