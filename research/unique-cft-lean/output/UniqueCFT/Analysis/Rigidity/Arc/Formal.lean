module

public import UniqueCFT.Analysis.Rigidity.Arc.Equation
public import UniqueCFT.Analysis.Rigidity.Arc.Compact

/-! A single formal pairing for all local arc tests. No compatibility
of the witnesses at different finite orders is assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open MvPowerSeries Formal

variable {k σ : Type} [Field k] [Fintype σ]

/-- Finite jet tests at all orders have a simultaneous formal solution
with the prescribed constant matrix. -/
theorem formal (f : σ → MvPowerSeries σ k) (D : σ → σ → MvPowerSeries σ k)
    (a : σ → σ → k)
    (h : ∀ N : ℕ, ∃ g : σ → σ → MvPowerSeries σ k,
      (∀ i j, constantCoeff (g i j) = a i j) ∧
      ∀ n ≤ N, ∀ φ : MvPowerSeries σ k →ₐ[k] Jet k n,
        IsLocalHom φ → (∀ i, φ (f i) = 0) →
        ∀ i j, φ ((∑ l, g i l * D l j) - ∑ l, g j l * D l i) = 0) :
    ∃ g : σ → σ → MvPowerSeries σ k,
      (∀ i j, constantCoeff (g i j) = a i j) ∧
      ∀ n : ℕ, ∀ φ : MvPowerSeries σ k →ₐ[k] Jet k n,
        IsLocalHom φ → (∀ i, φ (f i) = 0) →
        ∀ i j, φ ((∑ l, g i l * D l j) - ∑ l, g j l * D l i) = 0 := by
  have hc (s : Finset (Equation f)) : ∃ x : Index σ → k,
      ∀ e ∈ s, equation D e x = target a e := by
    obtain ⟨g,hg,ht⟩ := h (s.sup degree)
    let x (p : Index σ) := coeff p.2.2 (g p.1 p.2.1)
    refine ⟨x,?_⟩
    intro e he
    have hd := Finset.le_sup (f := degree) he
    cases e with
    | base i j =>
      exact congrArg (algebraMap k (Jet k 0)) (hg i j)
    | test n φ hl hf i j =>
      rw [test_apply]
      exact ht n hd φ hl hf i j
  obtain ⟨x,hx⟩ := linear_compact (J := Equation f) (V := fun e => Jet k (degree e))
    (equation D) (target a) (Formal.finite D) hc
  refine ⟨fun i j => entry i j x,?_,?_⟩
  · intro i j
    apply (algebraMap k (Jet k 0)).injective
    exact hx (.base i j)
  intro n φ hl hf i j
  rw [← test_apply D φ hl hf i j]
  exact hx (.test n φ hl hf i j)

end UniqueCFT.Rigidity.Arc
end
