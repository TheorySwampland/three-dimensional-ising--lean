module

public import UniqueCFT.Analysis.Rigidity.Gradient.Estimate
public import UniqueCFT.Analysis.Rigidity.Gradient.Exponent
public import UniqueCFT.Analysis.Rigidity.Approx.Artin

/-! The formal power relation implies the real gradient inequality,
in the original norm and with no choice of orthonormal coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open Filter Module MvPowerSeries
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type} [Fintype ι] [DecidableEq ι] {f : E → ℝ}

theorem gradient_real (b : Basis ι ℝ E) (h : AnalyticAt ℝ f 0) (hz : f 0 = 0)
    (hp : ∃ N : ℕ, let P := scalar (f ∘ b.equivFunL.symm)
      P ^ N ∈ (Ideal.span (Set.range (fun i => pderiv i P)))^(N+1)) :
    ∃ c θ : ℝ, 0 < c ∧ 1/2 ≤ θ ∧ θ < 1 ∧
      ∀ᶠ x in 𝓝 (0:E), 0 < f x → c*(f x)^θ ≤ ‖fderiv ℝ f x‖ := by
  obtain ⟨n,hn⟩ := hp
  obtain ⟨C,hC,hp⟩ := gradient_estimate (n := n) b (Approx.preserves ι) h hn
  have ht : ∀ᶠ x in 𝓝 (0:E), f x ≤ 1 :=
    h.continuousAt.eventually (eventually_le_nhds (hz.trans_lt zero_lt_one))
  exact gradient_exponent hC ht (fun _ => norm_nonneg _) hp

end UniqueCFT.Rigidity.Arc
end
