module

public import UniqueCFT.Entropy.Kosaki.TrialLimit

/-!
# Product estimates on a tail of a matrix sequence

Before the physical separation reaches the required lattice cutoff, the
joint can be replaced by its product for the convergence argument. Both
bounded-test comparisons depend only on the tail.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Matrix MeasureTheory Filter Mutual Set PulseWord.Algebra
open scoped Topology MatrixOrder Kronecker

variable {I J : ℕ → Type*}
    [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)]
    {ρ : ∀ n, Matrix (I n × J n) (I n × J n) ℝ} {C : ℝ} {G : ℝ → ℝ}

theorem matrix_info_tendsto_eventually (hρ : ∀ n, (ρ n).PosSemidef)
    (hr : ∀ n, (ρ n).trace = 1) (hb : ∀ᶠ n in atTop, ProductBound (ρ n) C)
    (hm : AEStronglyMeasurable (integrand G) (volume.restrict (Ioi 0)))
    (hp : ∀ t : ℝ, 0 < t → 1 / (1 + t) ≤ G t)
    (hi : InnerComparison ρ G) (ho : OuterComparison ρ G) :
    Tendsto (fun n => info (ρ n)) atTop (𝓝 (entropyIntegral G)) := by
  classical
  obtain ⟨m, hm'⟩ := hb.exists
  have hC := hm'.one_le (hr m)
  let σ (n : ℕ) := if ProductBound (ρ n) C then ρ n else product (ρ n)
  have he : ∀ᶠ n in atTop, σ n = ρ n := hb.mono fun _ h => ite_eq_left h
  have hs (n : ℕ) : (σ n).PosSemidef := by
    unfold σ
    split
    · exact hρ n
    · exact product_posSemidef (hρ n)
  have ht (n : ℕ) : (σ n).trace = 1 := by
    unfold σ
    split
    · exact hr n
    · exact trace_product (hr n)
  have hd (n : ℕ) : ProductBound (σ n) C := by
    unfold σ
    split
    · assumption
    · refine ProductBound.mono (C := 1) ?_ hC
      exact ⟨traceRight (ρ n), traceLeft (ρ n), traceRight_posSemidef (hρ n),
        (trace_traceRight _).trans (hr n), traceLeft_posSemidef (hρ n),
        (trace_traceLeft _).trans (hr n), by rw [one_smul]; exact le_rfl⟩
  have hi' : InnerComparison σ G := by
    intro t ht ε hε
    obtain ⟨X, hX⟩ := hi t ht ε hε
    refine ⟨X, ?_⟩
    filter_upwards [he, hX] with n hn h
    rwa [hn]
  have ho' : OuterComparison σ G := by
    intro t ht X hX ε hε
    filter_upwards [he, ho t ht X hX ε hε] with n hn h
    rwa [hn]
  exact (matrix_info_tendsto hs ht hd hm hp hi' ho').congr'
    (he.mono fun _ h => congrArg info h)

theorem trial_info_tendsto_eventually
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A B : VonNeumannAlgebra H}
    (hΩ : ‖Ω‖ = 1) (hρ : ∀ n, (ρ n).PosSemidef)
    (hr : ∀ n, (ρ n).trace = 1) (hb : ∀ᶠ n in atTop, ProductBound (ρ n) C)
    (hi : InnerTrials ρ Ω A B) (ho : OuterTrials ρ Ω A B) :
    Tendsto (fun n => info (ρ n)) atTop (𝓝 (mutualInfo Ω A B)) :=
  matrix_info_tendsto_eventually hρ hr hb
    ((integrand_continuous hΩ A B).aestronglyMeasurable measurableSet_Ioi)
    (fun _ ht => resolvent_lower hΩ A B ht) (hi.comparison hρ) (ho.comparison hΩ)

end UniqueCFT.Entropy.Kosaki
end
