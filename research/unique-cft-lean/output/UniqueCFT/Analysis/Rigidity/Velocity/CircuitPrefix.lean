module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitCurrent

/-! Each packet only tests proper prefixes of its occupied gaps,
ordered by chord length. Equal lengths are tested together. The
signed sum over all gaps may have either sign. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def sites (z : ι → ℕ) (w : ι → ℝ) :=
  (univ.filter fun i => w i ≠ 0).image z

def gaps (s : Finset ℕ) :=
  (s ×ˢ s).filter fun q => q.1 < q.2 ∧ ∀ k ∈ s, k ≤ q.1 ∨ q.2 ≤ k

def Prefix (p : ℕ → E) (z : ι → ℕ) (v : ι → E) (w : ι → ℝ) : Prop :=
  ∀ t : ℝ, (∃ q ∈ gaps (sites z w), t < ‖p q.2-p q.1‖) →
    0 ≤ ∑ q ∈ (gaps (sites z w)).filter (fun q => ‖p q.2-p q.1‖ ≤ t),
      ⟪flow z v w q.1,p q.2-p q.1⟫

variable [FiniteDimensional ℝ E]

def PrefixCurrent (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ (F : E → ℝ) (p : ℕ → E) (l b a : ℕ → ℝ)
    (n : ℕ), l n = 0 → (∀ i, 0 ≤ l i) →
    let J := fun i : Fin (n+1) => Velocity.current F p l b a i
    ∃ (m : ℕ) (u : Fin m → Fin (n+1) → ℝ),
      (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = 1) ∧ (∀ j, size (u j) ≤ N) ∧
      (∀ j, net J (u j) = 0) ∧
      (∑ j, cost (fun i => ‖p (i+1)-p i‖) n Fin.val J (u j)) ≤
        C * ∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2 ∧
      ∀ j, Prefix p Fin.val J (u j)

end UniqueCFT.Rigidity.Velocity.Circuit
end
