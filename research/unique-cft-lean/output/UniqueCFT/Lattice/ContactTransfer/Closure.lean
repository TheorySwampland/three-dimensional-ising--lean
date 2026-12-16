module

public import UniqueCFT.Entropy.Contact.Diagonal
public import UniqueCFT.Entropy.Contact.Triple
public import UniqueCFT.Lattice.Strip.Window.Box

/-! Finite-box realization passes from compactly supported tests to the
full open region. A common diagonal selection recovers all trials on
both regions, including their joint and product squares. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Entropy.Sweep Filter MeasureTheory
open scoped Topology
open Kosaki PulseWord.Algebra Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : ℕ → Pair} {Ω : H} {A B : VonNeumannAlgebra H}
    {S T : ℕ → VonNeumannAlgebra H}

/-- The scalar triple can be approximated first on a smaller algebra
and then by finite matrices. The common box subsequence may depend on
the smaller algebra before the last diagonal selection. -/
theorem Recovers.of_approx (h : ∀ k, Recovers P Ω (S k) (T k))
    (ha : ∀ x ∈ trialSet Ω A B, ∃ y : ℕ → ℝ × ℝ × ℝ,
      (∀ k, y k ∈ trialSet Ω (S k) (T k)) ∧ Tendsto y atTop (𝓝 x)) :
    Recovers P Ω A B := by
  classical
  intro φ hφ b
  let U (j m : ℕ) := matrixSet ((P (φ j)).joint m)
  have hs : (trialSet Ω A B).Nonempty := range_nonempty _
  have hu (j m : ℕ) : (U j m).Nonempty := matrixSet_nonempty _
  suffices hc : ∀ F : Finset (ℝ × ℝ × ℝ), (∀ x ∈ F, x ∈ trialSet Ω A B) → ∀ ε : ℝ, 0 < ε →
      ∃ᶠ j in atTop, ∃ m ≥ b j, ∀ x ∈ F, ∃ y ∈ U j m, dist x y < ε by
    obtain ⟨ψ,m,hψ,hm,hi⟩ := simultaneous_diagonal hs hu b hc
    exact ⟨ψ,m,hψ,hm,innerTrials_of_data hi⟩
  intro F hf ε hε
  choose! y hy ht using fun x hx => ha x (hf x hx)
  have hy' : ∀ᶠ k in atTop, ∀ x ∈ F, dist x (y x k) < ε/2 := by
    apply (eventually_all_finset F).mpr
    intro x hx
    simpa only [dist_comm x] using Metric.tendsto_nhds.mp (ht x hx) _ (half_pos hε)
  obtain ⟨k,hk⟩ := hy'.exists
  obtain ⟨ψ,m,hψ,hm,hi⟩ := h k φ hφ b
  choose! z hz ht' using fun x hx => hi.data (hy x hx k)
  have hz' : ∀ᶠ n in atTop, ∀ x ∈ F, dist (y x k) (z x n) < ε/2 := by
    apply (eventually_all_finset F).mpr
    intro x hx
    simpa only [dist_comm (y x k)] using Metric.tendsto_nhds.mp (ht' x hx) _ (half_pos hε)
  apply frequently_atTop.mpr
  intro j
  obtain ⟨n,hn,hn'⟩ := ((hψ.tendsto_atTop.eventually (eventually_ge_atTop j)).and hz').exists
  refine ⟨ψ n,hn,m n,hm n,?_⟩
  intro x hx
  refine ⟨z x n,hz x hx n,?_⟩
  exact lt_of_le_of_lt (dist_triangle _ (y x k) _) (by
    simpa only [add_halves] using add_lt_add (hk x hx) (hn' x hx))

theorem Recovers.of_inner_right (hi : Inner Ω T B)
    (h : ∀ n, Recovers P Ω A (T n)) : Recovers P Ω A B :=
  Recovers.of_approx (S := fun _ => A) h fun _ => trialSet_approx_right hi

theorem Recovers.of_inner_left (hi : Inner Ω S A) (hd : Apart A B)
    (h : ∀ n, Recovers P Ω (S n) B) : Recovers P Ω A B :=
  Recovers.of_approx (T := fun _ => B) h fun _ => trialSet_approx_left hi hd

theorem Recovers.of_inner (hi : Inner Ω S A) (hj : Inner Ω T B) (hd : Apart A B)
    (h : ∀ i j, Recovers P Ω (S i) (T j)) : Recovers P Ω A B :=
  Recovers.of_inner_left hi hd fun i => Recovers.of_inner_right hj (h i)

end UniqueCFT.StripWindow
end
