module

public import UniqueCFT.Entropy.SubmodularInfo

/-! Interface for an entropy averaged after pinning the spins in Z.
All measured sites are removed from the ambient pure state. -/

@[expose] public section
namespace UniqueCFT.Entropy.Partition

variable {ι : Type*} [DecidableEq ι]

/-- Mutual information in the conditional ensemble after measuring Z. -/
def info (S : Finset ι → Finset ι → ℝ) (Z A B : Finset ι) : ℝ :=
  cmi (S Z) A ∅ B

/-- For each record set Z, S Z A is the average entropy of the unmeasured
region A. Recording an additional region E decreases entropy by the
classical information gained, monotone in A and bounded by quantum information. -/
structure Law (U : Finset ι) (S : Finset ι → Finset ι → ℝ) : Prop where
  empty : ∀ Z ⊆ U, S Z ∅ = 0
  pure : ∀ Z ⊆ U, PureOn (S Z) (U \ Z)
  submodular : ∀ Z ⊆ U, Submodular (S Z)
  gain_le : ∀ {Z E A : Finset ι}, Z ⊆ U → E ⊆ U \ Z → A ⊆ U \ (Z ∪ E) →
    S Z A - S (Z ∪ E) A ≤ info S Z E A
  gain_mono : ∀ {Z E A B : Finset ι}, Z ⊆ U → E ⊆ U \ Z → A ⊆ B → B ⊆ U \ (Z ∪ E) →
    S Z A - S (Z ∪ E) A ≤ S Z B - S (Z ∪ E) B

end UniqueCFT.Entropy.Partition
