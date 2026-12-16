module

public import UniqueCFT.Lattice.Fusion.Sector
public import UniqueCFT.Lattice.Fusion.GhostDeletion

/-! Specialization of the single-arm estimate to two nonnegative magnetic probes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {N : ℕ} {K δ ε p q C : ℝ}

omit [DecidableEq V] in
private theorem sum_budget {h k : V → ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hp : 0 < p) (hq : 0 < q) (hs : (∑ x, h x) ≤ C / p) (ht : (∑ y, k y) ≤ C / q)
    (S T : Finset V) :
    ∑ i ∈ S ×ˢ T, p * q * (h i.1 * k i.2) ≤ C^2 := by
  have h₁ : p * ∑ x ∈ S, h x ≤ C :=
    (le_div_iff₀' hp).mp ((Finset.sum_le_univ_sum_of_nonneg hh).trans hs)
  have h₂ : q * ∑ y ∈ T, k y ≤ C :=
    (le_div_iff₀' hq).mp ((Finset.sum_le_univ_sum_of_nonneg hk).trans ht)
  have h₃ := mul_nonneg hp.le (Finset.sum_nonneg (s := S) fun x _ => hh x)
  have h₄ := mul_nonneg hq.le (Finset.sum_nonneg (s := T) fun y _ => hk y)
  rw [sq]
  refine le_trans (le_of_eq ?_) (mul_le_mul h₁ h₂ h₄ (h₃.trans h₁))
  rw [← Finset.mul_sum, Finset.sum_product, ← Finset.sum_mul_sum, mul_mul_mul_comm]

theorem ReadingAccurate.ghost {ι : Type} (hacc : ReadingAccurate N K δ ε)
    (g : Graph V E) (h k : V → ℝ) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hp : 0 < p) (hq : 0 < q) (hs : (∑ x, h x) ≤ C / p) (ht : (∑ y, k y) ≤ C / q)
    (hc : C^2 ≤ K) (S T : Finset V) (hu : ∀ x ∉ S, h x = 0) (hv : ∀ y ∉ T, k y = 0)
    (s : Fin N → Finset ι) (z : ι → V) (r : ι → ℝ) (hr : ∀ i j, j ∈ s i → 0 < r j)
    (f : Factors (Fusion.ghost g h k hh hk) Finset.univ (.inr false) (.inr true) p q s
      (fun i => .inl (z i)) r K δ)
    (fr : ∀ x ∈ S, ∀ y ∈ T,
      let G := Fusion.ghost g h k hh hk
      let B := ordinary Finset.univ
      Factors G B (.inl x) (.inl y) 1 (q^2) s (fun i => .inl (z i)) r K δ ∧
      1 / q^2 * G.corrIn B (.inl x) (.inl y) ≤ 2*K^3 ∧
      ∀ i j, j ∈ s i →
        1 / q^2 * G.corrIn B (.inl x) (.inl y) - (2*K^2+K)*δ ≤
        (1 * G.corrIn B (.inl x) (.inl (z j)) / r j) *
          (G.corrIn B (.inl (z j)) (.inl y) / q^2)) :
    let G := Fusion.ghost g h k hh hk
    |p / q * G.corr Finset.univ (.inr false) (.inr true) -
      wide (response s (fun i => p * G.corr Finset.univ (.inr false) (.inl (z i)) / r i)
        (fun j => G.corr Finset.univ (.inl (z j)) (.inr true) / q))| ≤ ε := by
  have he : Comparison (Fusion.ghost g h k hh hk) Finset.univ (ordinary Finset.univ)
      (.inr false) (.inr true) (S ×ˢ T)
      (fun i => .inl i.1) (fun i => .inl i.2) (fun i => h i.1 * k i.2)
      p q s (fun i => .inl (z i)) r K δ := by
    refine ⟨hp, hq, Finset.subset_univ _, ?_, fun i _ => mul_nonneg (hh _) (hk _),
      (sum_budget hh hk hp hq hs ht S T).trans hc, ghost_after_deletion g h k hh hk S T hu hv,
      fun _ _ _ => by simp [ordinary], hr, f, ?_, ?_, ?_⟩
    · rintro (x | (_ | _)) _ hx <;> simp [ordinary] at *
    · intro i hi
      exact (fr _ (Finset.mem_product.mp hi).1 _ (Finset.mem_product.mp hi).2).1
    · intro i hi
      exact (fr _ (Finset.mem_product.mp hi).1 _ (Finset.mem_product.mp hi).2).2.1
    · intro i hi
      exact (fr _ (Finset.mem_product.mp hi).1 _ (Finset.mem_product.mp hi).2).2.2
  simpa only [Graph.corrIn, Finset.mem_univ, and_self, ite_true] using hacc he

end UniqueCFT.Fusion

end
