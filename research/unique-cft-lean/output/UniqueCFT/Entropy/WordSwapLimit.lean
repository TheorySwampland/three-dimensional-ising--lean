module

public import UniqueCFT.Entropy.WordExchange
public import UniqueCFT.Entropy.WordCayleyLimit
public import UniqueCFT.Entropy.WordTest

/-! # Realizing the exchange by unitaries from the moving matrix algebras -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Amplification

open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F X : VonNeumannAlgebra H} {n : ℕ} {S : ℕ → VonNeumannAlgebra H}
    {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem blocks_star (T : ι → ι → H →L[ℂ] H) :
    star (blocks T) = blocks (fun i j => star (T j i)) := by
  apply entry_ext
  intro i j
  rw [entry_star, entry_blocks, entry_blocks]

omit [CompleteSpace H] in
theorem blocks_limit {T : ι → ι → H →L[ℂ] H} {Y : ℕ → ι → ι → H →L[ℂ] H}
    (h : ∀ i j (x : H), Tendsto (fun m => Y m i j x) atTop (𝓝 (T i j x)))
    (v : Space ι H) :
    Tendsto (fun m => blocks (Y m) v) atTop (𝓝 (blocks T v)) := by
  have ht : Tendsto (fun m i => blocks (Y m) v i) atTop (𝓝 (fun i => blocks T v i)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simp only [blocks_apply]
    exact tendsto_finsetSum _ (fun j _ => h i j (v j))
  exact ((PiLp.continuous_toLp 2 (fun _ : ι => H)).tendsto _).comp ht

theorem exchange_limit [NeZero n] (e : Chart F n) (hf : F ≤ X)
    (hs : Matrices atTop S X) :
    ∃ u : ℕ → unitary (Space (Fin n) H →L[ℂ] Space (Fin n) H),
      (∀ m, (u m).val ∈ ampli (Fin n) (S m)) ∧
      ∀ v : Space (Fin n) H, Tendsto (fun m => (u m).val v) atTop (𝓝 (exchange e v)) := by
  choose y K hy _ hv using fun i j => hs.recover (e.unit j i) (hf (e.unit_mem j i))
  refine Double.unitary_approx (b := fun m => blocks (fun i j => y i j m))
    (exchange_star e) (exchange_sq e) (fun m => blocks_mem fun i j => hy i j m) ?_ ?_
  · exact blocks_limit (fun i j x => (hv i j x).1)
  · simp only [exchange, blocks_star]
    exact blocks_limit (fun i j x => (hv j i x).2)

end UniqueCFT.Entropy.PulseWord.Algebra.Amplification
end
